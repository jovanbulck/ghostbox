/* Built-in example programs. */
(function (root) {
  'use strict';
  const EXAMPLES = [
    {
      id: 'sum',
      title: 'Sum loop',
      sems: ['inorder', 'ooo'],
      program:
`r0 <- i < 2          ; while (i < 2) {
beqz r0 6
r0 <- load[a + i]    ;   sum = sum + a[i]
sum <- sum + r0
i <- i + 1           ;   i = i + 1
jmp 0                ; }
hlt`,
      init:
`a = 0, i = 0, sum = 0, r0 = 0
[0] = 5
[1] = 4`,
      traces: {},
      desc:
`A loop that sums an array. Step through it and watch what the attacker observes.`,
    },
    {
      id: 'branch',
      title: 'Secret-dependent branch',
      sems: ['inorder', 'ooo'], ni: true,
      program:
`r0 <- load[0]        ; address 0 contains a secret
beqz r0 3
r0 <- load[1]        ; if the secret is not 0, load from address 1
hlt`,
      init:
`r0 = 0
[0] = 7 secret
[1] = 3
[2] = 5`,
      run2: { 'm:0': 0 },
      traces: {},
      desc:
`The program branches on a secret, which breaks non-interference.`,
    },
    {
      id: 'pwleak',
      title: 'Password check: leaky',
      sems: ['inorder', 'ooo'], ni: true,
      program:
`i <- 0               ; int check_pwd(char *input) {
r <- 0
c <- i < n           ;   for (i = 0; i < n; i++)
beqz c 10
x <- load[in + i]
y <- load[pwd + i]
d <- x == y          ;     if (input[i] != pwd[i])
beqz d 11            ;       return 0;
i <- i + 1
jmp 2
r <- 1               ;   return 1;
hlt                  ; }`,
      init:
`n = 2, in = 10, pwd = 20
[10] = 1             ; input (chosen by the attacker)
[11] = 2
[20] = 1 secret      ; the password
[21] = 5 secret`,
      run2: { 'm:20': 7, 'm:21': 5 },
      traces: {},
      desc:
`Returns as soon as a character differs, so the number of loop iterations depends on the password.`,
    },
    {
      id: 'pwct',
      title: 'Password check: constant-time',
      sems: ['inorder', 'ooo'], ni: true,
      program:
`i <- 0               ; int check_pwd(char *input) {
rv <- 0              ;   int rv = 0;
c <- i < n           ;   for (i = 0; i < n; i++)
beqz c 9
x <- load[in + i]
y <- load[pwd + i]
rv <- rv | (x ^ y)   ;     rv |= input[i] ^ pwd[i];
i <- i + 1
jmp 2
r <- rv == 0         ;   return (rv == 0);
hlt                  ; }`,
      init:
`n = 2, in = 10, pwd = 20
[10] = 1             ; input (chosen by the attacker)
[11] = 2
[20] = 1 secret      ; the password
[21] = 5 secret`,
      run2: { 'm:20': 7, 'm:21': 5 },
      traces: {},
      desc:
`Always compares all characters, combining differences with <i>or</i> (|) and <i>xor</i> (^) instead of returning early.`,
    },
    {
      id: 'ooo',
      title: 'Out-of-order walkthrough',
      sems: ['ooo'],
      program:
`i <- 2 + 2
n <- load[12]
r0 <- i < n
beqz r0 5
i <- 4 * i
i <- i + 1
hlt`,
      init:
`i = 0, n = 0, r0 = 0
[12] = 7`,
      traces: { ooo: 'f f f e0 c fT f e3 e0 e1 c c c' },
      desc:
`Click <b>Run to end</b> and step back through it: the attacker mispredicts the branch, and <i>i</i> ← <i>i</i> + 1 executes transiently before it is squashed.`,
    },
    {
      id: 'v1',
      title: 'Spectre v1: bounds-check bypass',
      sems: ['ooo'],
      program:
`len <- load[a - 1]   ; length field stored before the array
r0 <- i < len        ; if (i < len) {
beqz r0 5
r0 <- load[a + i]    ;   r0 = a[i]
leak r0              ;   leak(r0)
hlt                  ; }`,
      init:
`a = 1, len = 0, i = 2, r0 = 0
[0] = 2              ; len
[1] = 3              ; a[0]
[2] = 5              ; a[1]
[3] = 1234 secret`,
      traces: { ooo: 'f f fN f f e3 e4 e0 e1 c c c' },
      desc:
`The attacker passes the out-of-bounds index <i>i</i> = 2 and mispredicts the bounds check. Compare with <b>In-order</b>.`,
    },
    {
      id: 'v1mask',
      title: 'Spectre v1: index masking',
      sems: ['ooo'], ni: true,
      program:
`len <- load[a - 1]
r0 <- i < len        ; if (i < len) {
beqz r0 6
i <- i % len         ;   i = i % len
r0 <- load[a + i]    ;   r0 = a[i]
leak r0              ;   leak(r0)
hlt                  ; }`,
      init:
`a = 1, len = 0, i = 2, r0 = 0
[0] = 2
[1] = 3
[2] = 5
[3] = 1234 secret`,
      traces: { ooo: 'f f fN f f f e0 e3 e4 e5 e1 c c c' },
      desc:
`The index is masked with <i>i</i> % <i>len</i> before the access.`,
    },
    {
      id: 'v1fence',
      title: 'Spectre v1: fence',
      sems: ['ooo'], ni: true,
      program:
`len <- load[a - 1]
r0 <- i < len        ; if (i < len) {
beqz r0 6
fence                ;   speculation barrier
r0 <- load[a + i]    ;   r0 = a[i]
leak r0              ;   leak(r0)
hlt                  ; }`,
      init:
`a = 1, len = 0, i = 2, r0 = 0
[0] = 2
[1] = 3
[2] = 5
[3] = 1234 secret`,
      traces: { ooo: 'f f fN f f f e0 e1 c c c' },
      desc:
`A <b>fence</b> after the bounds check.`,
    },
    {
      id: 'v2',
      title: 'Spectre v2: branch target injection',
      sems: ['ooo'],
      program:
`r0 <- load[7]        ; load a secret into r0
fptr <- load[8]      ; load a "function pointer" to a trusted function
jmp fptr             ; call the trusted function (it returns to 3)
hlt                  ; done
leak r0              ; gadget: some code elsewhere in the program
r0 <- 0              ; trusted function: just clears the secret
jmp 3                ;   and returns`,
      init:
`r0 = 0, fptr = 0
[7] = 1234 secret
[8] = 5              ; address of the trusted function`,
      traces: { ooo: 'f f f@4 f e0 e3 e1 c c c f f c c' },
      desc:
`The attacker steers the indirect jump to the gadget at address 4.`,
    },
    {
      id: 'v4',
      title: 'Spectre v4: speculative store bypass',
      sems: ['ooo'],
      program:
`r0 <- 0
store[4 + 3] <- r0   ; overwrite the secret with 0
r1 <- load[7]        ; load address 7 into r1, should read 0
leak r1
hlt`,
      init:
`r0 = 0, r1 = 0
[7] = 1234 secret`,
      traces: { ooo: 'f f f f c e1 e2 e0 c c f f e0 e1 c c' },
      desc:
`The load speculatively bypasses the older store that overwrites the secret, and reads the stale value.`,
    },
    {
      id: 'scratch',
      title: 'Empty program',
      sems: ['inorder', 'ooo'],
      program:
`; ISA:  r <- e   r <- load[e]   store[e] <- r   jmp e   beqz r v
;       fence    hlt    leak r   (= dummy <- load[r])
r0 <- load[x]
hlt
`,
      init:
`x = 1
[1] = 42 secret`,
      traces: {},
      desc: `Write your own program and initial state.`,
    },
  ];
  if (typeof module !== 'undefined' && module.exports) module.exports = EXAMPLES;
  else root.EXAMPLES = EXAMPLES;
})(this);
