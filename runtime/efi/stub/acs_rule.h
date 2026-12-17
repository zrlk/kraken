// The peer-to-peer rule a DOMAINS K6 function is handed out under (device
// failure at teardown: a misbehaving function's requests must reach the
// IOMMU). Pure: no hardware access, so that a host test compiles it as is.
// PCI Express Base Specification 6.0: Device/Port Type (PCI Express
// Capabilities register bits 7:4, 7.5.3.2), the ACS Extended Capability
// (ID 000Dh) and its ACS Control register (7.7.11.3): bit 0 Source
// Validation Enable, bit 2 P2P Request Redirect Enable, bit 3 P2P Completion
// Redirect Enable, bit 4 Upstream Forwarding Enable (6.12); its ACS
// Capability register (7.7.11.2) has the same bit positions. Upstream
// Forwarding is hardwired 0 in a function, and in a Root Port whose Root
// Complex lacks Redirected Request Validation, so it is required only where
// the capability says it is implemented (a Switch Downstream Port must
// implement it).
#pragma once

#include <stdint.h>

// One bridge above the function (nearest first), or the function itself.
struct AcsPort {
  bool pcie;      // has a PCI Express capability
  uint8_t type;   // its Device/Port Type
  bool has_acs;   // has the ACS Extended Capability
  uint16_t ctrl;  // its ACS Control register
  uint16_t cap;   // its ACS Capability register
};

enum AcsVerdict : int {
  kAcsPass = 0,
  kAcsRefuseConventional,  // a conventional bridge, or a PCI Express to PCI/PCI-X bridge (a shared bus, no ACS)
  kAcsRefuseNoAcs,         // a Switch Downstream Port without the ACS capability
  kAcsRefuseBits,          // a port with ACS whose control lacks a required bit
  kAcsRefusePeers,         // behind a link, a function with present peers (AcsHasPeers) that lacks ACS against them
  kAcsRefuseDeep,          // more bridges than the walk takes
  kAcsRefuseNoRoot,        // bridges above it, but the walk reached no Root Port
};

// A pass that rests on a named platform premise, printed by the caller so
// that a board log shows which case applied.
enum AcsPremise : int {
  kAcsPremiseNone = 0,
  kAcsPremiseRootComplex,    // no bridge above: an integrated function's requests all reach the remapping unit
  kAcsPremiseRootPortNoAcs,  // a Root Port without ACS: no peer-to-peer between root ports inside the Root Complex
};

struct AcsResult {
  int verdict;      // AcsVerdict
  int at;           // the bridge index the verdict (or the premise) names; -1: the function
  int premise = 0;  // AcsPremise, for a pass
};

constexpr uint8_t kAcsTypeRootPort = 0x4, kAcsTypeUpstream = 0x5, kAcsTypeDownstream = 0x6;
constexpr uint16_t kAcsSourceValidation = 1u << 0, kAcsRequestRedirect = 1u << 2,
                   kAcsCompletionRedirect = 1u << 3, kAcsUpstreamForwarding = 1u << 4;
constexpr uint16_t kAcsRedirectBits = kAcsRequestRedirect | kAcsCompletionRedirect;
constexpr uint16_t kAcsDownstreamBits = kAcsSourceValidation | kAcsRedirectBits | kAcsUpstreamForwarding;

// Whether f's device has another function a peer request could reach:
// another present function (Vendor ID not FFFFh) of a multi-function device
// (mfd: function 0's Header Type bit 7), or virtual functions enabled (SR-IOV
// Control VF Enable, or NumVFs not 0, 7.9.3.3 and 7.9.3.7). vendor[0..8):
// the Vendor IDs of the device's functions 0-7.
inline bool AcsHasPeers(bool mfd, const uint16_t* vendor, int self_fn, bool sriov, uint16_t sriov_ctrl,
                        uint16_t num_vfs) {
  if (sriov && ((sriov_ctrl & 1) != 0 || num_vfs != 0)) return true;
  if (!mfd) return false;
  for (int i = 0; i < 8; ++i) {
    if (i != self_fn && vendor[i] != 0xFFFF) return true;
  }
  return false;
}

// bridges[0..n): the bridges above the function, nearest first. None (a
// Root Complex Integrated Endpoint or a function on a root bus): it passes
// on the root-complex premise, peers or not (Request Redirect is optional in
// an RCiEP, 6.12.1.2; peer-to-peer there is the Root Complex's own logic).
// peers: AcsHasPeers; behind a link a function with peers needs its own ACS
// with both redirects. self: the function's own ACS. Verify only: the rule
// reads what firmware set and writes nothing.
inline AcsResult AcsRule(const AcsPort* bridges, int n, bool peers, const AcsPort& self) {
  if (n == 0) return {kAcsPass, 0, kAcsPremiseRootComplex};
  bool root = false;
  int premise = kAcsPremiseNone, premise_at = 0;
  for (int i = 0; i < n && !root; ++i) {
    const AcsPort& b = bridges[i];
    if (!b.pcie) return {kAcsRefuseConventional, i};
    if (b.type == kAcsTypeRootPort) {
      // Requests go up into the Root Complex and its address translation; a
      // Root Port with ACS must have both redirects set, and Upstream
      // Forwarding too where its capability has it.
      const uint16_t need = kAcsRedirectBits | (b.cap & kAcsUpstreamForwarding);
      if (b.has_acs && (b.ctrl & need) != need) return {kAcsRefuseBits, i};
      if (!b.has_acs) {
        premise = kAcsPremiseRootPortNoAcs;
        premise_at = i;
      }
      root = true;
      continue;
    }
    if (b.type == kAcsTypeUpstream) continue;  // not a peer-to-peer routing point for this rule
    if (b.type == kAcsTypeDownstream) {
      if (!b.has_acs) return {kAcsRefuseNoAcs, i};
      if ((b.ctrl & kAcsDownstreamBits) != kAcsDownstreamBits) return {kAcsRefuseBits, i};
      continue;
    }
    return {kAcsRefuseConventional, i};  // PCI Express to PCI/PCI-X (0111b), or any other type
  }
  if (!root) return {kAcsRefuseNoRoot, n - 1};  // only switch ports up to the host bridge: malformed
  if (peers && (!self.has_acs || (self.ctrl & kAcsRedirectBits) != kAcsRedirectBits)) return {kAcsRefusePeers, -1};
  return {kAcsPass, premise_at, premise};
}
