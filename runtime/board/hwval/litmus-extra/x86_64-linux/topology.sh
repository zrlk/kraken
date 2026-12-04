#!/bin/sh
# CPU topology at run time (no root): sourced by run_kit.sh, or run directly to print it.
#   kit_topology FILE   writes the table to FILE and sets
#     KIT_ORDER   the CPUs this process may use, comma-separated: the first sibling of
#                 every physical core (ascending), then the other SMT siblings
#     KIT_NPHYS   number of physical cores among them
#     KIT_NLOG    number of logical CPUs among them
# Sources: /sys/devices/system/cpu/cpu*/topology/{thread_siblings_list,core_id,
# physical_package_id}, /sys/devices/system/cpu/cpu*/online, and this process's
# Cpus_allowed_list (so `taskset` restricts the kit too).
# KIT_PART=0xd81 (say) keeps only the CPUs whose /proc/cpuinfo `CPU part` (MIDR part
# number) is that value, so every test thread runs on a core of one CPU type.
# kit_cpu_parts: "cpu part" lines from /proc/cpuinfo (none on x86)
kit_cpu_parts() {
  awk -F: '/^processor/ {p = $2 + 0} /^CPU part/ {gsub(/[ \t]/, "", $2); print p, $2}' /proc/cpuinfo 2>/dev/null
}
kit_topology() {
  _f=${1:-/dev/stdout}
  _allowed=$(awk '/^Cpus_allowed_list:/ {print $2}' /proc/self/status 2>/dev/null)
  _parts=$(kit_cpu_parts)
  _rows=$(for _d in /sys/devices/system/cpu/cpu[0-9]*; do
      _c=${_d##*/cpu}
      if [ -r "$_d/online" ] && [ "$(cat "$_d/online")" = 0 ]; then continue; fi
      if [ -n "${KIT_PART:-}" ] && ! echo "$_parts" | awk -v c="$_c" -v p="$KIT_PART" '$1 == c && $2 == p {f = 1} END {exit !f}'; then continue; fi
      _sib=$(cat "$_d/topology/thread_siblings_list" 2>/dev/null || echo "$_c")
      _core=$(cat "$_d/topology/core_id" 2>/dev/null || echo "$_c")
      _pkg=$(cat "$_d/topology/physical_package_id" 2>/dev/null || echo 0)
      echo "$_c $_pkg $_core $_sib"
    done)
  _out=$(echo "$_rows" | awk -v allowed="$_allowed" '
    function expand(s, a,   n, i, p, r, k) {
      n = split(s, p, ",")
      for (i = 1; i <= n; i++) {
        if (split(p[i], r, "-") == 2) { for (k = r[1] + 0; k <= r[2] + 0; k++) a[k] = 1 }
        else if (p[i] != "") a[p[i] + 0] = 1
      }
    }
    NF >= 4 { cpu[NR] = $1 + 0; pkg[NR] = $2; core[NR] = $3; sib[NR] = $4; n = NR }
    END {
      if (allowed != "") expand(allowed, ok); else for (i = 1; i <= n; i++) ok[cpu[i]] = 1
      # rank of each allowed cpu within its sibling group (group = package + sibling list)
      m = 0
      for (i = 1; i <= n; i++) if (cpu[i] in ok) { m++; c[m] = cpu[i]; g[m] = pkg[i] "/" sib[i]; co[m] = core[i]; pk[m] = pkg[i]; sl[m] = sib[i] }
      for (i = 1; i <= m; i++) { r = 0; for (j = 1; j <= m; j++) if (g[j] == g[i] && c[j] < c[i]) r++; rank[i] = r }
      nphys = 0; for (i = 1; i <= m; i++) if (rank[i] == 0) nphys++
      order = ""; maxr = 0; for (i = 1; i <= m; i++) if (rank[i] > maxr) maxr = rank[i]
      for (r = 0; r <= maxr; r++) {
        # ascending cpu number within each rank
        cnt = 0; for (i = 1; i <= m; i++) if (rank[i] == r) { cnt++; s[cnt] = c[i] }
        for (a = 1; a <= cnt; a++) for (b = a + 1; b <= cnt; b++) if (s[b] < s[a]) { t = s[a]; s[a] = s[b]; s[b] = t }
        for (a = 1; a <= cnt; a++) order = order (order == "" ? "" : ",") s[a]
      }
      printf "ORDER=%s\nNPHYS=%d\nNLOG=%d\n", order, nphys, m
      for (i = 1; i <= m; i++) printf "ROW cpu %d package %s core_id %s siblings %s smt_rank %d\n", c[i], pk[i], co[i], sl[i], rank[i]
    }')
  KIT_ORDER=$(echo "$_out" | awk -F= '/^ORDER=/ {print $2}')
  KIT_NPHYS=$(echo "$_out" | awk -F= '/^NPHYS=/ {print $2}')
  KIT_NLOG=$(echo "$_out" | awk -F= '/^NLOG=/ {print $2}')
  if [ -n "${KIT_PART:-}" ] && [ -z "$KIT_ORDER" ]; then echo "topology.sh: no usable CPU has CPU part $KIT_PART" >&2; exit 1; fi
  [ -n "$KIT_ORDER" ] || { KIT_NLOG=$( (nproc || getconf _NPROCESSORS_ONLN) 2>/dev/null); KIT_NPHYS=$KIT_NLOG
    KIT_ORDER=$(awk -v n="$KIT_NLOG" 'BEGIN { for (i = 0; i < n; i++) printf "%s%d", (i ? "," : ""), i }'); }
  {
    echo "logical CPUs usable: $KIT_NLOG; physical cores: $KIT_NPHYS; SMT: $( [ "$KIT_NLOG" -gt "$KIT_NPHYS" ] && echo yes || echo no)"
    echo "allowed (Cpus_allowed_list): ${_allowed:-unknown}"
    [ -n "${KIT_PART:-}" ] && echo "KIT_PART: only CPUs with CPU part $KIT_PART"
    [ -n "$_parts" ] && echo "CPU part per cpu: $(echo "$_parts" | awk '{printf "%s%s=%s", (NR > 1 ? " " : ""), $1, $2}')"
    echo "order (first sibling of each core, then the other siblings): $KIT_ORDER"
    echo "$_out" | awk '/^ROW / {sub(/^ROW /, ""); print}'
  } > "$_f"
}
if [ "${0##*/}" = topology.sh ]; then kit_topology; fi
