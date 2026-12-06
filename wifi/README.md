# Wi-Fi station stack: device-independent parts

Library code for a WPA2-PSK station, written in the `.u` surface language and compiled by scc
(`scc -I wifi/crypto …`).  Nothing here is certified yet: the programs are outside scc's certified
fragments (loops, memory, fixed-width operations).

## crypto/

| Module | What | Tested against |
|---|---|---|
| `Bytes.u` | byte buffers (one byte per slot), range-checked get/put, big-endian words, fill, copy, compare, order; checked writes (`putBc`, `put2c`, `put4c`, `fillBc`, `copyBc`: 0 written, 1 refused with nothing written) for builders and test fixtures; aborting writes (`putBx`, `put2x`, `put4x`: the write, or the program aborts) where a misfit can only be a bug | through the tests below; checked writes in `frame/test_put.u` |
| `OBytes.u` | the same operations on own (unpublished) byte buffers, which hold key material | through the tests below |
| `Sha1.u` | SHA-1 over a caller-owned context of 105 words: schedule (0-79), H (80), HMAC inner (85) and outer (90) states, U (95), accumulator (100); messages published or own | RFC 3174 section 7.3 (four vectors) |
| `Hmac.u` | HMAC-SHA1; the key fills the inner and outer slots of the context, then any number of messages reuse them; 20-byte fast path on slot U | RFC 2202 section 3 (seven cases) |
| `Pbkdf2.u` | PBKDF2-HMAC-SHA1; the WPA2 passphrase-to-PMK mapping | RFC 6070 (vectors 1-3, 5, 6); IEEE 802.11 passphrase examples |
| `Prf.u` | the IEEE 802.11 PRF; the PTK for CCMP (PRF-384, Min/Max ordering) | IEEE 802.11 PRF vectors (192, 256 bits); a 384-bit case and the PTK computed from the definition |
| `EapolMic.u` | EAPOL-Key MIC, key descriptor version 2 (HMAC-SHA1-128, MIC at byte 81) | a message-2 frame, MIC computed from the definition; tamper and length refusals |
| `Aes.u` | AES-128 key expansion, block encryption and decryption over a caller-owned context (S-boxes computed, never published) | FIPS-197 C.1, B, A.1 (round key 10); S-box against its inverse |
| `KeyWrap.u` | AES key wrap (RFC 3394, 128-bit KEK): unwrap for the GTK/IGTK key data, wrap for test frames | RFC 3394 section 4.1; a 32-byte case computed from the definition; corruption and length refusals |
| `Cmac.u` | AES-128-CMAC (RFC 4493); the BIP-CMAC-128 MIC of protected management frames (check and set) | RFC 4493 section 4 (subkeys, examples 1-4); BIP MICs of a deauthentication and a beacon computed from the definition |
| `TestLib.u`, `TestAes.u` | helpers shared by the tests: exit codes, byte ramps (`TestLib.u`); big-endian words into published and own buffers (`TestAes.u`) | (test code) |

Key material stays own: keys, passphrases, the PMK and PTK output buffers and the SHA-1 context
are own buffers that every call takes and hands back, and none is ever published.  Messages,
labels and frames are published.  A caller allocates the context once (`newBuf[U32] kv` with
`kv = nameI 105`) and keeps it for the session; `micKey` loads the KCK states into it, and
`micSet`/`micCheck` then reuse them for every frame.

Conventions: a buffer travels with its length as an index (`b, nv` with `nv : Int[n]`), and every
access is tested against it.  An unchecked write out of range does nothing, so frame builders and
test fixtures use the checked writes: a builder adds up their statuses and returns 0 (or its
failure code) when one was refused, and a test exits 255 when a fixture does not fit its buffer.
Unchecked writes remain only where the index is in range by construction (a buffer of fixed size
allocated in the same function, or a loop bounded by the buffer's length).  Entry points allocate their scratch buffers once; loops allocate
nothing (the allocator never frees).  Branches and indices depend on lengths and counters only,
except where a module's header says otherwise; no constant-time property is claimed.

## sta/

| Module | What | Tested against |
|---|---|---|
| `Supp.u` | the supplicant side of the 4-way handshake and the group key handshake (WPA2-PSK, CCMP, descriptor version 2): one call per received EAPOL frame returns the answer frame and what to install; replay counter, ANonce and MIC checks; PTK kept apart from the TPTK of the last message 1; a repeated message 3 is answered without reinstalling | one session of nine frames (`test_supp.u`): messages 1-4 and the group handshake from the 802.11 passphrase example's PMK, expected frames and MICs computed from the definitions; replay, tamper, wrong ANonce, out-of-order and malformed frames |
| `Gtk.u` | the group keys after codes 2 and 3: the key data unwrapped with the KEK, then the GTK KDE (key id, Tx, GTK) and the IGTK KDE (key id, IPN, IGTK) found among the other elements | key data laid out per the 802.11 KDE format (`test_gtk.u`): GTK and IGTK found; no GTK, overlong element, 33-byte GTK refused; the same key data wrapped by an independent RFC 3394 implementation, unwrapped and parsed, and refused when one wrapped byte changes |
| `Sta.u` | the station: one call per received 802.11 frame joins the AP and runs the handshake. Probe request; beacon or probe response with the SSID, AP's RSN element through the policy check; open authentication; association with the station's RSN element; EAPOL in data frames handed to `Supp.u`, answers wrapped back; message 3's RSN element (unwrapped key data) compared with the beacon's byte for byte, else deauthentication (reason 17); deauthentication from the AP drops the keys. Session buffer layout in the header | two joins against a scripted AP (`test_sta.u`, 24 steps): frames written from the 802.11, LLC/SNAP and EAPOL-Key layouts, `test_supp.u`'s EAPOL frames inside data frames, message 3 with real wrapped key data (RSN element, GTK and IGTK KDEs; GTK and IGTK checked through `gtkFrom`); wrong SSID, refused AKM, out-of-order, foreign BSSID, protected, replayed and downgraded frames |

The session's public part (addresses, nonces, RSN element, replay counter, stage) is one published
buffer, and its keys (PMK, PTK, TPTK) one own buffer.

## frame/

| Module | What | Tested against |
|---|---|---|
| `Fb.u` | small helpers: unsigned compare, little- and big-endian 16-bit fields, broadcast address | through the tests below |
| `Ie.u` | element walk: find by id, check that elements tile a range, find a vendor element by OUI and type; overrun checks | element lists built from the 802.11 layout; overrun and truncation refusals |
| `Rsn.u` | the RSN element: parse into fields, policy check (CCMP, PSK, MFP), the station's element, byte compare of message 3's element with the beacon's | the board AP's element rebuilt from its reported security parameters; field-boundary refusals |
| `Mgmt.u` | management frames: build probe request, open authentication, association request (with the station's RSN element), deauthentication; parse beacon/probe response (SSID, RSN element, channel), authentication and association responses, deauthentication/disassociation | frames written byte for byte from the 802.11 layouts by a separate program; address, subtype, length and protected-bit refusals |
| `Data.u` | EAPOL in 802.11 data frames (LLC/SNAP, ethertype 88-8E): wrap to the AP; find the EAPOL frame in a data or QoS data frame from the AP | frames written byte for byte from the 802.11 and LLC/SNAP layouts; address, ethertype, length and protected-bit refusals |
| `Tcheck.u` | exit-code helpers for the frame tests | (test code) |
| `test_put.u` | (test) checked writes straddling a buffer's end are refused and write nothing; builders return 0 or refuse when a write does not fit | (test code) |

Builder and parser signatures are in each module's header.  Frames are published buffers; the
station's addresses and RSN element come from Supp.u's session buffer (`sp[0..6)` AA, `sp[6..12)`
SPA, `sp[88..)` the RSN element).

## Tests

`wifi/run_tests.sh [--arch x64|arm|both] [TEST.u …]` builds every `wifi/*/test_*.u` (import path: the test's directory, then `wifi/crypto`, then `wifi/frame`) for x86-64 and
AArch64 (run under qemu-aarch64) and prints one line per test and architecture.  A test exits 0
when every vector agrees; otherwise its exit status names the failing vector and word (see the
test's header comment); exit status 255 means a fixture write did not fit its buffer (checked
writes, `Bytes.u`).
