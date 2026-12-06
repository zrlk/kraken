#!/usr/bin/env python3
"""Compare the signature-only census of a premise render with sigonly_allow.txt.

usage: sigonly.py CENSUS ALLOW [--write OUT]
  CENSUS  `<dir>.sigonly`, written by CheckPremises.freeze next to its output dir: one `<kind>\t<name>` line for every
          constant that some text prints by signature only and whose meaning no text fixes.  The kind comes from
          the Lean environment (CheckPremises.sigKind): `def`, `opaque`, `inductive`, `axiom`, and a `projection` or
          `constructor` whose structure or inductive is itself not frozen with a body.  Instances, recursors,
          theorems, and projections/constructors of frozen types are not listed.
  ALLOW   one name per line (`#` comments; text after a TAB is a note)
  --write also write the census names (sorted, one per line) to OUT, for review
Exit codes: 0 every census name is listed; 1 a name is not listed (a new signature-only definition: give it a language
root in CheckPremises.lean, or list it in ALLOW, in the same change and under its approval token); 2 usage or input
error, including an EMPTY census while the allow list is not empty (fail closed).  Listed names that are not in
the census are reported, not failed (a shipped guard renders fewer roots).
"""
import sys


def main():
    a = sys.argv[1:]
    if len(a) not in (2, 4) or (len(a) == 4 and a[2] != '--write'):
        print(__doc__.split('\n')[2]); sys.exit(2)
    try:
        rows = [l.rstrip('\n').split('\t') for l in open(a[0], encoding='utf-8') if l.strip()]
        listed = [l.split('\t')[0].strip() for l in open(a[1], encoding='utf-8') if l.strip() and not l.startswith('#')]
    except OSError as e:
        print(f'sigonly: {e}'); sys.exit(2)
    if any(len(r) != 2 for r in rows):
        print(f'sigonly: {a[0]}: malformed line (want <kind>TAB<name>)'); sys.exit(2)
    if not rows and listed:
        # fail closed: a render that wrote no census (or an empty one) must not pass as "every listed name absent"
        print(f'sigonly: EMPTY census {a[0]} while {len(listed)} names are listed: the census was not written; '
              f'the check did not run')
        sys.exit(2)
    kind = {n: k for k, n in rows}
    names = sorted(kind)
    if len(a) == 4:
        with open(a[3], 'w', encoding='utf-8') as fh: fh.write(''.join(n + '\n' for n in names))
    have = set(listed)
    new = [n for n in names if n not in have]
    gone = [n for n in listed if n not in kind]
    for n in gone: print(f'sigonly: listed, not in this census (frozen now, or not printed): {n}')
    for n in new: print(f'sigonly: NEW signature-only {kind[n]}: {n}')
    print(f'sigonly: {len(names)} signature-only constants, {len(listed)} listed, {len(new)} new, '
          f'{len(gone)} listed but absent -> {"OK" if not new else "FAIL"}')
    sys.exit(1 if new else 0)


if __name__ == '__main__':
    main()
