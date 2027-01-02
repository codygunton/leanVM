import ProverX64V3Clmul.Runtime.Threads.Inv.Gen.Site

/-!
# The pool's invariant, general: T workers, many claims, a ghost count of joins

The invariant of one site (`Inv`), on the run's own states, with the ghost `jc i`, the joins of worker `i` since
the publication. Before the publication (`Pre`) thread 0 owns the claims' bytes: its view agrees with `V` on them,
and the entry word is closed in memory, so no worker joins; the publication is the landing of thread 0's store to
the entry word, which no older entry passes (`Fenced`, `fenced_pass`). After it (`Pub`):

- **the claims** (`ClaimSt`, the ghost claim map, read off the counter and the phases): claim `c` not yet drawn
  (memory agrees with `V` on its output, no buffer holds it), held with its ticket, under way (`Prog c` of its
  claimer's view, no other buffer holds it), or done (`Post c` of some thread's view, no other buffer holds it);
- **the joins**: the entry word counts them (`ent`), each an exit or a worker now joined (`bal`); thread 0's wait
  reads `exited` equal to them only when no worker is joined (`wait`, `out`); a worker joins at most `cap` times,
  as many as the generations it can still see (`cap`, the double join's bound), so the joins are at most `3 T`;
- **the counter's room**: the tickets past the tasks are the exits, the workers that drew one and thread 0's
  (`ctr`), so the counter stays below `n + b (3 T + 3)` (`Site.Ok.room`);
- **the buffers**: no entry on the input or the words; an entry on a claim's output only in its claimer's buffer.
-/

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

/-! ## Counting -/

/-- `f 0 + … + f (k - 1)`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumTo f k + f k

theorem sumTo_congr {f g : Nat → Nat} : ∀ {T : Nat}, (∀ i < T, f i = g i) → sumTo f T = sumTo g T
  | 0, _ => rfl
  | T + 1, h => by
    simp only [sumTo]
    rw [sumTo_congr (fun i hi ↦ h i (by omega)), h T (by omega)]

theorem sumTo_le {f g : Nat → Nat} : ∀ {T : Nat}, (∀ i < T, f i ≤ g i) → sumTo f T ≤ sumTo g T
  | 0, _ => Nat.le_refl _
  | T + 1, h => by
    simp only [sumTo]
    exact Nat.add_le_add (sumTo_le (fun i hi ↦ h i (by omega))) (h T (by omega))

theorem sumTo_const {f : Nat → Nat} {k : Nat} : ∀ {T : Nat}, (∀ i < T, f i ≤ k) → sumTo f T ≤ k * T
  | 0, _ => by simp [sumTo]
  | T + 1, h => by
    simp only [sumTo, Nat.mul_succ]
    exact Nat.add_le_add (sumTo_const (fun i hi ↦ h i (by omega))) (h T (by omega))

theorem sumTo_zero {f : Nat → Nat} {T : Nat} (h : ∀ i < T, f i = 0) : sumTo f T = 0 :=
  Nat.le_zero.mp (Nat.le_trans (sumTo_const (k := 0) (fun i hi ↦ Nat.le_of_eq (h i hi))) (by simp))

/-- **One term changed.** -/
theorem sumTo_upd {f g : Nat → Nat} {i : Nat} : ∀ {T : Nat}, i < T → (∀ j < T, j ≠ i → f j = g j) →
    sumTo f T + g i = sumTo g T + f i
  | 0, hi, _ => absurd hi (Nat.not_lt_zero _)
  | T + 1, hi, h => by
    simp only [sumTo]
    by_cases hT : i = T
    · subst hT
      rw [sumTo_congr (fun j hj ↦ h j (by omega) (by omega))]
      omega
    · have := sumTo_upd (f := f) (g := g) (T := T) (by omega) (fun j hj hji ↦ h j (by omega) hji)
      rw [h T (by omega) (Ne.symm hT)]
      omega

/-- The value at `i` changed to `v`. -/
def upd {α : Type} (f : Nat → α) (i : Nat) (v : α) : Nat → α := fun j ↦ if j = i then v else f j

@[simp] theorem upd_same {α : Type} (f : Nat → α) (i : Nat) (v : α) : upd f i v i = v := by simp [upd]

theorem upd_ne {α : Type} (f : Nat → α) {i j : Nat} (v : α) (h : j ≠ i) : upd f i v j = f j := by simp [upd, h]

/-! ## The phases' classes -/

namespace Ph

/-- A worker joined: in `drain` or at its exit. -/
def jn : Ph → Bool
  | take | got _ | claim _ | exit => true
  | _ => false

/-- A worker that drew a ticket past the tasks in its current join. -/
def xs (n : Nat) : Ph → Bool
  | got c => decide (n ≤ c)
  | exit => true
  | _ => false

/-- Thread 0 drew its ticket past the tasks. -/
def d0 (n : Nat) : Ph → Bool
  | got c => decide (n ≤ c)
  | close | wait _ | out => true
  | _ => false

/-- Thread 0 closed the entry word. -/
def cl0 : Ph → Bool
  | wait _ | out => true
  | _ => false

/-- Thread 0 after the publication. -/
def disp : Ph → Bool
  | bump | wake | take | got _ | claim _ | close | wait _ | out => true
  | _ => false

/-- A worker after the publication. -/
def wrk : Ph → Bool
  | start | idle | gated | take | got _ | claim _ | exit => true
  | _ => false

/-- Holding the ticket `c`. -/
def holds (c : Nat) : Ph → Prop
  | got c' | claim c' => c' = c
  | _ => False

/-- **May still buffer a claim's output**: in a claim, back from one in `drain`, or left `drain` by a load of the
counter (no locked step since the claim) up to the exit's or the close's locked step. -/
@[simp] def bt : Ph → Prop
  | take | claim _ | exit | close => True
  | _ => False

instance (p : Ph) : Decidable p.bt := by cases p <;> unfold bt <;> infer_instance

end Ph

/-- **The joins a worker can still make**: as many as the generations it can see from the one it remembers, `G0`
and the bump's `G0 + 1`. -/
def cap (G0 r : Nat) : Nat := if G0 ≤ r then r + 2 - G0 else 1

section
variable (P : Site)

/-- The workers joined. -/
def nJ (ps : Nat → Ph) : Nat := sumTo (fun i ↦ if i = 0 then 0 else (ps i).jn.toNat) P.T

/-- The tickets past the tasks held by the workers' current joins, and thread 0's. -/
def nX (ps : Nat → Ph) : Nat := sumTo (fun i ↦ if i = 0 then 0 else ((ps i).xs P.n).toNat) P.T + ((ps 0).d0 P.n).toNat

end

variable {L M B G : Type}

section
variable (A : Arch L M B G) (R : Rd M B) (C : Cls L) (P : Site) (V : M)
  (Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop) (Post : Nat → M → Prop)
  (Hb : Nat → BitVec 64 → Prop) (fl : Prop)

/-- The word at `a` in memory. -/
abbrev W (S : Sys L M B G) (a : BitVec 64) : Nat := wd (R.byte S.mem) a

/-- Thread `i`'s thread pointer (`0` when there is no thread `i`). -/
def tbOf (S : Sys L M B G) (i : Nat) : BitVec 64 := ((S.thr i).map Thr.tb).getD 0

/-- No entry of thread `j`'s buffer names a byte of claim `c`'s output. -/
def NoW (S : Sys L M B G) (j c : Nat) : Prop := ∀ e ∈ (S.buf j).flatten, ∀ x, R.Names e x → ¬ P.wr c x

/-- **The ghost claim map, for claim `c`**: not drawn; held with its ticket by `i`; under way by `i` (its state in the
claim, from its protocol state `ls i` at the call, holding the bytes `Hb i`); done. -/
def ClaimSt (S : Sys L M B G) (ps : Nat → Ph) (ls : Nat → L) (c : Nat) : Prop :=
  (W R S P.ctr ≤ c ∧ Agree R (P.wr c) S.mem V ∧ ∀ j < P.T, NoW R P S j c) ∨
  (∃ i < P.T, ps i = .got c ∧ Agree R (P.wr c) S.mem V ∧ ∀ j < P.T, NoW R P S j c) ∨
  (∃ i < P.T, ps i = .claim c ∧ (∃ t, S.thr i = some t ∧ Prog c (tbOf S i) (ls i) t.st (S.view A i) (Hb i) fl) ∧
    ∀ j < P.T, j ≠ i → NoW R P S j c) ∨
  (c < W R S P.ctr ∧ (∀ i < P.T, ¬ (ps i).holds c) ∧
    ∃ i < P.T, Post c (S.view A i) ∧ ∀ j < P.T, j ≠ i → NoW R P S j c)

/-- **Before the publication.** -/
structure Pre (S : Sys L M B G) (ps : Nat → Ph) (ls : Nat → L) : Prop where
  p0 : (∃ k < 3, ps 0 = .st k) ∨ ps 0 = .bump
  pw : ∀ i, 1 ≤ i → i < P.T → (ps i).free
  gen : W R S P.gen = P.G0
  rem : ∀ i, 1 ≤ i → i < P.T → ps i ≠ .start → C.rem (ls i) ≤ P.G0
  closed : Closed (W R S P.ent)
  bw : ∀ i, 1 ≤ i → i < P.T → Off R P.Trk (S.buf i).flatten
  view : Agree R P.X (S.view A 0) V
  vctr : ps 0 ≠ .st 0 → wd (R.byte (S.view A 0)) P.ctr = 0
  vexi : ps 0 = .st 2 ∨ ps 0 = .bump → wd (R.byte (S.view A 0)) P.exi = 0
  ng : Off R (In8 P.gen) (S.buf 0).flatten
  b0 : ps 0 ≠ .bump → Fenced R (S.buf 0) ∧ Off R (In8 P.ent) (S.buf 0).flatten
  b1 : ps 0 = .bump → ∃ bb e, S.buf 0 = bb ++ [[e]] ∧ ZeroSt R P.ent e ∧ Fenced R bb ∧ Off R (In8 P.ent) bb.flatten
  td : ∀ i < P.T, ∀ g ∈ S.buf i, TD R P.Trk g

/-- **After the publication.** -/
structure Pub (S : Sys L M B G) (ps : Nat → Ph) (ls : Nat → L) (jc : Nat → Nat) : Prop where
  p0 : (ps 0).disp
  pw : ∀ i, 1 ≤ i → i < P.T → (ps i).wrk
  gen : W R S P.gen = if ps 0 = .bump then P.G0 else P.G0 + 1
  rem : ∀ i, 1 ≤ i → i < P.T → ps i ≠ .start → C.rem (ls i) ≤ W R S P.gen
  cap : ∀ i, 1 ≤ i → i < P.T → (ps i = .start → jc i = 0) ∧ jc i ≤ cap P.G0 (C.rem (ls i)) ∧
    (ps i = .gated → jc i < cap P.G0 (C.rem (ls i)))
  jc0 : jc 0 = 0
  ent : W R S P.ent = sumTo jc P.T + if (ps 0).cl0 then closedBit else 0
  bal : sumTo jc P.T = W R S P.exi + nJ P ps
  wait : ∀ j, ps 0 = .wait j → j = sumTo jc P.T
  out : ps 0 = .out → nJ P ps = 0
  ctr : W R S P.ctr % P.b = 0 ∧ W R S P.ctr + 1 ≤ P.n + P.b * (W R S P.exi + nX P ps + 1)
  tick : ∀ i c, i < P.T → (ps i).holds c → c % P.b = 0 ∧ c < W R S P.ctr
  tcl : ∀ i c, i < P.T → ps i = .claim c → c < P.n
  uniq : ∀ i j c, i < P.T → j < P.T → (ps i).holds c → (ps j).holds c → i = j
  rd : Agree R P.rd S.mem V
  bufT : ∀ i < P.T, ∀ e ∈ (S.buf i).flatten, ∀ x, R.Names e x → P.Trk x →
    (∃ c, P.Cl c ∧ P.wr c x) ∧ (ps i).bt
  claims : ∀ c, P.Cl c → ClaimSt A R P V Prog Post Hb fl S ps ls c
  td : ∀ i < P.T, ∀ g ∈ S.buf i, TD R P.Trk g
  /-- Thread 0 drew its ticket past the tasks: every claim's ticket is drawn. -/
  drawn : (ps 0).d0 P.n → P.n ≤ W R S P.ctr

/-- **Each free worker's buffer holds its own bytes only**: `Cls.own` of its thread pointer; a worker in its start
is the start predicate's (it buffers its box and its handle's count too). -/
def OwnBuf (S : Sys L M B G) (ps : Nat → Ph) : Prop :=
  ∀ i t, 1 ≤ i → i < P.T → S.thr i = some t → (ps i).free → ps i ≠ .start →
    ∀ e ∈ (S.buf i).flatten, ∀ x, R.Names e x → C.own t.tb x

/-- **The threads' private bytes stay theirs**: the threads' pointers are distinct, no buffer holds an entry on
another thread's private byte, and no group of a buffer two entries on the same private byte of its thread; and each
thread's view (memory through its buffer, its own stores to its private bytes, streaming ones too, among them) agrees
on its private bytes with its state's copy (`Cls.sm`, `sm`): it alone writes them, and each of its moves leaves the
copy as the view it wrote (`Classified.smv`). -/
structure Priv (S : Sys L M B G) : Prop where
  dtb : ∀ i j, i < P.T → j < P.T → i ≠ j → tbOf S i ≠ tbOf S j
  buf : ∀ i < P.T, ∀ e ∈ (S.buf i).flatten, ∀ x, R.Names e x → ∀ j < P.T, j ≠ i → ¬ C.pv (tbOf S j) x
  td : ∀ i < P.T, ∀ g ∈ S.buf i, TD R (C.pv (tbOf S i)) g
  sm : ∀ i < P.T, ∀ t, S.thr i = some t → SmAg R C t.tb (S.view A i) t.st

/-- The value of the shared word `k` in memory. -/
abbrev wv (S : Sys L M B G) (k : Nat) : Nat := (P.sh k).v (R.byte S.mem)

/-- **A sleeper whose word left the value it slept on has a wake pending** (the one lemma's statement, for the
pool's futexes and the shared words'): each sleeper, asleep on `a`, is at a futex wait on `a` with a value `v`; if
the wait is one of `Tr`, the word at `a` still holds `v`, or some thread's state owes a wake on `a` (`Pw`). -/
def Pend (Tr : L → BitVec 64 → Nat → Prop) (Pw : L → BitVec 64 → Prop) (S : Sys L M B G) : Prop :=
  ∀ j t a, S.thr j = some t → t.mode = .asleep a → ∃ v, A.wait t.st = some (a, v) ∧
    (Tr t.st a v → A.word S.mem a = v ∨ ∃ i ti, S.thr i = some ti ∧ Pw ti.st a)

/-- A claim's wait on a shared word: at no phase, on the word's futex address, at a value one sleeps on. -/
def ShTr (s : L) (a : BitVec 64) (v : Nat) : Prop := C.ph s = none ∧ ∃ k < P.ns, a = (P.sh k).fa ∧ (P.sh k).q v

/-- **The threads' modes, for the liveness**: a thread that is not running is at a futex wait, its buffer empty
(`wt`: it slept with an empty buffer, and no other thread's move adds to it, so a woken one can return); a claim's
sleeper whose word left its value has a wake pending (`sl`); a running word's guarded bytes are held by a thread at
no phase, its winner (`rn`). -/
structure RunOk (Hb : Nat → BitVec 64 → Prop) (S : Sys L M B G) : Prop where
  wt : ∀ i < P.T, ∀ t, S.thr i = some t → t.mode ≠ .run → A.wait t.st ≠ none ∧ S.buf i = []
  sl : Pend A (ShTr C P) C.pw S
  rn : ∀ k < P.ns, ¬ (P.sh k).inc ((P.sh k).v (R.byte S.mem)) → ¬ (P.sh k).done ((P.sh k).v (R.byte S.mem)) →
    ∃ i < P.T, ∃ t, S.thr i = some t ∧ C.ph t.st = none ∧ ∀ x, (P.sh k).g x → Hb i x

variable (Lo : G → BitVec 64 → Prop) in
/-- **A byte no thread holds**, not the library's, named by no buffer. -/
def Free (S : Sys L M B G) (x : BitVec 64) : Prop :=
  ¬ Lo S.lib x ∧ (∀ i < P.T, ¬ Hb i x) ∧ ∀ j < P.T, ∀ e ∈ (S.buf j).flatten, ¬ R.Names e x

variable (Lo : G → BitVec 64 → Prop) in
/-- **The bytes the threads hold** (`Hb i`, ghost: the blocks thread `i` took from the library in its claims, `Lo`
the library's bytes): apart from each other, off the tracked bytes, every thread's private bytes, the bytes a free
worker may write and the read-only bytes, none the library's; no other thread's buffer names one; no group of a thread's buffer has two entries on
one byte it holds or of the library (so a block it takes back has no such pair); the threads' modes are `RunOk`. The
shared words' bytes, the guarded bytes of a word not begun and the bytes a complete word published are no thread's,
not the library's, and no buffer names one (a word is written by locked steps only; what it guards is its winner's
while it runs); the published bytes are off the tracked, private and free workers' bytes and off the words (they
were the winner's). The read-only bytes are free and hold their values in memory (`ro`). A guarded read-only byte is
not the library's; once its guard reads complete in memory it holds its value there and no buffer names it; before,
only its owner's buffer may name it (`rq`); no buffer names a guard's byte, so every thread's view of a guard is
memory's (`rg`, `HeldOk.rd_view`). -/
structure HeldOk (S : Sys L M B G) : Prop where
  apart : ∀ i j, i < P.T → j < P.T → i ≠ j → ∀ x, Hb i x → ¬ Hb j x
  off : ∀ i < P.T, ∀ x, Hb i x → ¬ P.Trk x ∧ (∀ tb, ¬ C.pv tb x) ∧ (∀ tb, ¬ C.own tb x) ∧ ¬ C.ro x
  lib : ∀ i < P.T, ∀ x, Hb i x → ¬ Lo S.lib x
  buf : ∀ j < P.T, ∀ e ∈ (S.buf j).flatten, ∀ x, R.Names e x → ∀ i < P.T, i ≠ j → ¬ Hb i x
  td : ∀ i < P.T, ∀ g ∈ S.buf i, TD R (fun x ↦ Hb i x ∨ Lo S.lib x) g
  run : RunOk A R C P Hb S
  sw : ∀ x, P.Sw x → Free R P Hb Lo S x
  inc : ∀ k < P.ns, (P.sh k).inc (wv R P S k) → ∀ x, (P.sh k).g x → Free R P Hb Lo S x
  done : ∀ k < P.ns, (P.sh k).done (wv R P S k) → ∀ x, (P.sh k).pub (R.byte S.mem) x →
    Free R P Hb Lo S x ∧ ¬ P.Trk x ∧ (∀ tb, ¬ C.pv tb x) ∧ (∀ tb, ¬ C.own tb x) ∧ ¬ P.Sw x
  ro : ∀ x, C.ro x → Free R P Hb Lo S x ∧ R.byte S.mem x = C.rv x
  rq : ∀ x, C.rq x → ¬ Lo S.lib x ∧
    (C.rd (R.byte S.mem) x → R.byte S.mem x = C.rv x ∧ ∀ j < P.T, ∀ e ∈ (S.buf j).flatten, ¬ R.Names e x) ∧
    ∀ j < P.T, tbOf S j ≠ C.rqo x → ∀ e ∈ (S.buf j).flatten, ¬ R.Names e x
  rg : ∀ x y, C.rq x → C.rgb x y → ¬ Lo S.lib y ∧ ∀ j < P.T, ∀ e ∈ (S.buf j).flatten, ¬ R.Names e y

/-- The bytes of the shared words, the bytes they guard and those a complete word published in `S`. -/
def ShB (S : Sys L M B G) (x : BitVec 64) : Prop :=
  P.Sw x ∨ ∃ k < P.ns, (P.sh k).g x ∨ (P.sh k).pub (R.byte S.mem) x

/-- **A byte the held bytes' clauses do not track in `S`**: no thread holds it, it is no shared word's, guarded or
published byte, no read-only or guarded read-only byte (a worker's start names such bytes: its box). -/
def Nt (S : Sys L M B G) (x : BitVec 64) : Prop :=
  (∀ j < P.T, ¬ Hb j x) ∧ ¬ P.Sw x ∧ ¬ C.ro x ∧ ¬ RqB C x ∧
    ∀ k < P.ns, ¬ (P.sh k).g x ∧ ¬ (P.sh k).pub (R.byte S.mem) x

/-- **The site's invariant**: the threads `0 .. T-1` and no other, at the states `ms`, each at a phase `ps i`
read off its protocol state `ls i` (`Ph.pre`), which is its state but in a claim or its start, thread 0 the
dispatcher, and
`Pre` (no join yet) or `Pub`, with the ghost counts of joins; no buffer of a thread that is not there; each free
worker's buffer on its own bytes; the private bytes kept (`Priv`). In a claim the phase (with its ticket) and the
protocol state (the one at the claim's call) are ghost, as `jc` is: the machine keeps no copy of either after the
call, and the claimer's state is linked to them only by `ClaimSt`'s `Prog`. So are the bytes each thread holds
(`Hb`, `HeldOk`), and the flag `fl` ("a claimer's request was refused"), which only a claimer's refused move raises
(`Cls.nul`, `inv_move_w`) and which every claimer's `Prog` reads. A worker in its start (`ps i = .start`) is ghost
as a claimer is: no protocol state, no phase of its state; the start predicate `St i Hb S` (per run, `start_move`'s
prefix facts: HANDOFF 4f; it reads the held bytes, so that it can say no thread holds its box) stands for them, and it
holds no byte. -/
abbrev InvW (Lo : G → BitVec 64 → Prop) (St : Nat → (Nat → BitVec 64 → Prop) → Sys L M B G → Prop) (S : Sys L M B G) (ls ms : Nat → L)
    (ps : Nat → Ph) (jc : Nat → Nat) : Prop :=
  (∀ j, (S.thr j).map Thr.st = if j < P.T then some (ms j) else none) ∧ (∀ j, P.T ≤ j → S.buf j = []) ∧
    (∀ i < P.T, ps i ≠ .start → C.ph (ls i) = some (ps i).pre ∧ C.wk (ls i) = decide (i ≠ 0)) ∧
    (∀ i < P.T, (∀ c, ps i ≠ .claim c) → ps i ≠ .start → ms i = ls i) ∧
    ((Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post Hb fl S ps ls jc) ∧ OwnBuf R C P S ps ∧
    Priv A R C P S ∧ HeldOk A R C P Hb Lo S ∧ ∀ i < P.T, ps i = .start → St i Hb S ∧ ∀ x, ¬ Hb i x

@[inherit_doc InvW]
def Inv (Lo : G → BitVec 64 → Prop) (St : Nat → (Nat → BitVec 64 → Prop) → Sys L M B G → Prop) (S : Sys L M B G) : Prop :=
  ∃ (Hb : Nat → BitVec 64 → Prop) (fl : Prop) (ls ms : Nat → L) (ps : Nat → Ph) (jc : Nat → Nat),
    InvW A R C P V Prog Post Hb fl Lo St S ls ms ps jc


end

end ProverAsm.Threads.Inv.Gen
