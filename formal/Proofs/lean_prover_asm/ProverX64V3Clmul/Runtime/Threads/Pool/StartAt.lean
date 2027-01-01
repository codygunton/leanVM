import ProverX64V3Clmul.Runtime.Threads.Pool.WindowThm

/-!
# The workers at the next window's start, re-based at `out` (threads, step 2)

`WinEnd` asks `WinStart` at thread 0's arrival `b` at `out`, on the run re-based at `b` (`Run.after`). Its pool part
is `Pool/Carry.lean`'s (`poolAt_after`, `cw_after`, `gs_after`, `h0_after`). This file gives the workers' part from
where each worker stands at `b` (`WPos`, the window's induction):

- `wpos_out`: the pool closed and quiet at `b` (`CW`: no worker joined), a worker's `WPos` at `b` is a walked place
  of its loop there (`Walked0` on the re-based run, with its words `XAt` and its buffer naming only its frame and
  `Bo`), or a path not walked from some `n₀ ≤ b`, not back since (`OffFrom`). The places inside `drain` and on the
  way into or back from it are joined, so `CW` excludes them; a stop entry is the window's stop branch;
- `ParkFeet.after`: a worker's parking premises at horizon 0 on the re-based run, from those on the run and the
  array word at `b` (`ParkFeet.arr` gives it below a horizon);
- `winStart_of_walked`: `WinStart` at `b` when every worker stands at a walked place there (no start, `St` empty).

A worker on a path not walked at `b` (inside its start, or on the parking path, possibly on the way back after the
generation's load at 103) is not yet re-based: that needs `ParkStart0`/`StartIn` on the re-based run, whose
history-free forms the parking path's `PT.back195` and the start's statement from a moment inside it do not give yet
(HANDOFF, thirty-ninth part).
-/

/-- **Re-basing twice is re-basing once**: the run from `w`, from its moment `d` on, is the run from `w + d`. -/
theorem ProverAsm.Threads.Run.after_after {L M B G : Type} {A : ProverAsm.Threads.Arch L M B G}
    (r : ProverAsm.Threads.Run A) (w d : Nat) : (r.after w).after d = r.after (w + d) := by
  simp only [ProverAsm.Threads.Run.after, Nat.add_assoc]

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.DrainWalk ProverAsm.Threads.Start
open ProverAsm.Threads.Lift (IS)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)}

/-- **No stop entry up to `d + m`**: none before `d`, and none before `m` on the run re-based at `d`. -/
theorem noStopBefore_after {T d m : Nat} (h : NoStopBefore r T d) (hm : NoStopBefore (r.after d) T m) :
    NoStopBefore r T (d + m) := fun m' hm' j h1 h2 ↦ by
  rcases Nat.lt_or_ge m' d with h' | h'
  · exact h m' h' j h1 h2
  · have h'' : ¬ StopAt r j (d + (m' - d)) := hm (m' - d) (by omega) j h1 h2
    rwa [show d + (m' - d) = m' by omega] at h''

/-- **Joined stays joined while the worker keeps the pool's words** (`joinedH_next`). -/
theorem joinedH_quiet_run {p : BitVec 64} {i n : Nat} (hlw : WordsOff r p i) (hJ : JoinedH r p i n) :
    ∀ m, n ≤ m → Lift.Quiet r i (WordByte p) n m → JoinedH r p i m := by
  intro m hnm
  induction m, hnm using Nat.le_induction with
  | base => exact fun _ ↦ hJ
  | succ m hnm ih =>
    intro hq
    have hJm := ih fun j h1 h2 ↦ hq j h1 (by omega)
    exact (joinedH_next hlw fun hIS ↦ hq m hnm (by omega) hIS).2 hJm

/-- **Where a worker stands at a wait's end**: with the pool closed and quiet at `d` (`CW`: no worker joined) and no
stop entry of its up to `d`, its `WPos` at `d` is a walked place of its loop (`Walked0` on the run re-based at `d`,
with its words and its buffer naming only its frame and `Bo`), or a path not walked since some `n₀ ≤ d`, not back
since. In `drain`, on the way into it and back from it, the worker is joined (in `drain` by `joinedH_quiet_run`: its
steps there keep the words). -/
theorem wpos_out {k T i d : Nat} {p sp cura q56 cv : BitVec 64} {Bo : BitVec 64 → Prop} (hlw : WordsOff r p i)
    (hi : 1 ≤ i) (hT : i < T) (hcw : CW r p T d) (hns : ∀ n ≤ d, ¬ StopAt r i n)
    (h : WPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp cura q56 cv Bo i d) :
    (Walked0 (lib := lib) (Call := Call) (Spawn := Spawn) k (r.after d) p sp cura q56 i ∧
        XAt (r.after d) i cura cv 0 ∧ BufIn (r.after d) i 0 (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q)) ∨
      ∃ n₀ ≤ d, OffFrom k r p sp cura q56 cv Bo i n₀ ∧ ∀ m', n₀ < m' → m' ≤ d → ¬ Back k r i m' := by
  have hnj : ¬ JoinedH r p i d := joinedAny_zero_iff.mp hcw.2.2.2 i hi hT
  cases h with
  | free t s mid ht hr hat hs hrest hb _ hx => exact .inl ⟨.inl ⟨t, s, mid, ht, hr, hat, hs, hrest⟩, hx, hb⟩
  | load t j ht hr hj hw hR h64 hb _ hx => exact .inl ⟨.inr (.inl ⟨t, j, ht, hr, hj, hw, hR, h64⟩), hx, hb⟩
  | join t ht hr hw hrc hra hR hb _ hx => exact .inl ⟨.inr (.inr ⟨t, ht, hr, hw, hrc, hra, hR⟩), hx, hb⟩
  | into _ _ _ _ _ _ _ _ _ _ hJ _ _ _ _ => exact absurd hJ hnj
  | drain n _ hnd _ _ _ _ hJ _ hq _ _ _ _ => exact absurd (joinedH_quiet_run hlw hJ d hnd hq) hnj
  | ret _ _ _ _ _ hJ _ _ => exact absurd hJ hnj
  | stop n₀ hn hst => exact absurd hst (hns n₀ hn)
  | off n₀ hn hfrom hbk _ => exact .inr ⟨n₀, hn, hfrom, hbk⟩

variable {k : Nat} {L : PoolLayout} {rt : Runtime} {i num N : Nat} {sp0 : BitVec 64}
  {Wf : Nat → Nat → BitVec 64 → Prop}

/-- **A place of the parking path, re-based at `b`**: the places are the state's, but the way back's load at 195,
whose history may lie before `b`; re-based, it is `pre := True`. -/
theorem PT.after {k : Nat} {f : PF} {cur wp tb off : BitVec 64} {h : Bool} {pre : Prop} {n₀ m b : Nat}
    {st : MachineState} :
    PT r i k f cur wp tb off h pre n₀ m st → PT (r.after b) i k f cur wp tb off h True 0 0 st
  | .cut j h1 h2 h3 => .cut j h1 h2 h3
  | .ecall h1 h2 h3 h4 h5 h6 => .ecall h1 h2 h3 h4 h5 h6
  | .fut h1 h2 h3 h4 h5 h6 h7 => .fut h1 h2 h3 h4 h5 h6 h7
  | .stop h => .stop h
  | .ud2 h => .ud2 h
  | .back66 h1 h2 h3 => .back66 h1 h2 h3
  | .back195 h1 h2 h3 _ h7 => .back195 h1 h2 h3 (.inl trivial) h7

/-- **Where a worker stands on its parking path at `b`, re-based at `b`** (`ParkStart0`'s `PPos … True 0 0`): the
same place, segment or wait, with the same count's base. -/
theorem PPos.after {k : Nat} {f : PF} {rt : Runtime} {cur wp tb off : BitVec 64} {F : BitVec 64 → Prop}
    {x : Nat} {pre : Prop} {n₀ b : Nat} :
    PPos k r i f rt cur wp tb off F x pre n₀ b → PPos k (r.after b) i f rt cur wp tb off F x True 0 0
  | .seg h t s mid ht hr htb hat hs hrest hc =>
    .seg h t s mid ht hr htb hat hs (fun s' hm ↦ eventually_weaken _ _ _ _ (fun _ hp ↦ hp.after) (hrest s' hm)) hc
  | .here h t ht hr htb hpt hc => .here h t ht hr htb hpt.after hc
  | .wait t ht hmode htb hb hfa hc => .wait t ht hmode htb hb hfa hc

/-- **The parking bytes mapped on the re-based run**, no stop entry before `d`. -/
theorem ParkInv.after {f : PF} {cur wp tb off : BitVec 64} {T d : Nat}
    (I : ParkInv Call r i f rt cur wp tb off T) (hN : NoStopBefore r T d) :
    ParkInv Call (r.after d) i f rt cur wp tb off T where
  mapF m hm := I.mapF (d + m) (noStopBefore_after hN hm)
  len m hm := I.len (d + m) (noStopBefore_after hN hm)
  gen m hm := I.gen (d + m) (noStopBefore_after hN hm)
  mFlag m hm := I.mFlag (d + m) (noStopBefore_after hN hm)
  mCura m hm := I.mCura (d + m) (noStopBefore_after hN hm)
  mCount m hm := I.mCount (d + m) (noStopBefore_after hN hm)
  mPark m hm := I.mPark (d + m) (noStopBefore_after hN hm)
  mErrno m hm := I.mErrno (d + m) (noStopBefore_after hN hm)
  stk m hm := I.stk (d + m) (noStopBefore_after hN hm)

/-- **A worker's parking premises at the next window's start** (`WinStart.hPF0` at `d`): at horizon 0 nothing is
asked of the footprints; the rest is static, or the run's at `d` (buffers, the worker's thread, the library's
states, the mappings before the first stop), and the array word at `d`. -/
theorem ParkFeet.after (P : ParkFeet Call k r L rt i num 0 sp0 Wf) {d : Nat} (hN : NoStopBefore r L.T d)
    (harr : WordAt (Vw r i d) (L.p + BitVec.ofNat 64 576) 8 L.wp.toNat) (Wf' : Nat → Nat → BitVec 64 → Prop) :
    ParkFeet Call k (r.after d) L rt i num 0 sp0 Wf' where
  hp := P.hp
  hlib := P.hlib
  hsys := P.hsys
  herr := P.herr
  hne := P.hne
  hsp := P.hsp
  hns := P.hns
  stops := P.stops
  hLM := P.hLM
  hOA := P.hOA
  hok m := P.hok (d + m)
  hiT := P.hiT
  hY := P.hY
  h0 := bufsOk_run r P.h0 d
  hthr0 := thr_some_run r P.hthr0 d
  hf _ _ h := absurd h (Nat.not_lt_zero _)
  hapS _ _ _ h := absurd h (Nat.not_lt_zero _)
  hapA _ _ _ h := absurd h (Nat.not_lt_zero _)
  hlibA m := P.hlibA (d + m)
  harr0 := harr
  hapC _ _ _ h := absurd h (Nat.not_lt_zero _)
  hcown m := P.hcown (d + m)
  hapCur _ _ _ h := absurd h (Nat.not_lt_zero _)
  hcT := P.hcT
  hI w64 := (P.hI w64).after hN

/-- **The workers' and the pool's part of the next window's start, every worker at a walked place** (`WinStart` at
`b`, with no worker in its start): the pool's invariant and `CW` at `b` (`poolAt_after`, `cw_after`, `gs_after`,
`h0_after`), no stop entry before `b`, each worker's parking premises at horizon 0 and the array word at `b`
(`ParkFeet.after`), each worker's `Bo` off the pool's words, and each worker at a walked place at `b` with its words
and its buffer naming only its frame and `Bo` (`wpos_out`'s first case). -/
theorem winStart_of_walked {sp0 : Nat → BitVec 64} {num : Nat → Nat} {Bo K : Nat → BitVec 64 → Prop}
    {Kb : Nat → Nat → BitVec 64 → Prop} {b : Nat} (h0 : BufsOk (r.s 0)) (hnone : ∀ j m, L.T ≤ j → ¬ IS r j m)
    (hP : PoolAt r L.p L.T b) (hcw : CW r L.p L.T b) (hN : NoStopBefore r L.T b)
    (hPF : ∀ j, 1 ≤ j → j < L.T → ∀ Wf, ParkFeet Call k r L rt j (num j) 0 (sp0 j) Wf)
    (harr : ∀ j, 1 ≤ j → j < L.T → WordAt (Vw r j b) (L.p + BitVec.ofNat 64 576) 8 L.wp.toNat)
    (hBoW : ∀ j q, 1 ≤ j → j < L.T → Bo j q → ¬ WordByte L.p q)
    (hW : ∀ j, 1 ≤ j → j < L.T →
      Walked0 (lib := lib) (Call := Call) (Spawn := Spawn) k (r.after b) L.p (sp0 j - 376#64)
          (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (BitVec.ofNat 64 (3 * num j)) j ∧
        XAtL (r.after b) L j 0 ∧
        BufIn (r.after b) j 0 (fun q ↦ InRange (wframe (sp0 j - 376#64)) 80 q ∨ Bo j q)) :
    WinStart lib Call Spawn r L rt k sp0 num Bo K Kb (fun _ ↦ False) b where
  h0 := bufsOk_run r h0 b
  gs := gs_after hcw
  P0 := poolAt_after hP hcw hnone
  cw := cw_after hcw
  hb0e j hj hjT := (hW j hj hjT).2.2.mono fun q hq hoff ↦ by
    have P := hPF j hj hjT (fun _ _ _ ↦ False)
    rcases (hoff : WordByte L.p q ∨ ¬ (InRange (wframe (sp0 j - 376#64)) 80 q ∨ Bo j q)) with hw | hn
    · rcases hq with hf | hb
      · exact pool_not_frame P.hY.apart (P.hY.lay 0#64).nwP P.hY.nwF (.inl hw) hf
      · exact hBoW j q hj hjT hb hw
    · exact hn hq
  hPF0 j hj hjT Wf := (hPF j hj hjT (fun _ _ _ ↦ False)).after hN (harr j hj hjT) Wf
  hPS0 j hj hjT _ hW0 := absurd (hW j hj hjT).1 hW0
  x0w j hj hjT _ := (hW j hj hjT).2.1
  hSt _ h := h.elim
  hthr _ h := h.elim
  hS _ h := h.elim
  hfK _ h := h.elim
  hlib _ _ h := h.elim
  hD _ _ h := h.elim
  hmap _ _ h := h.elim

end

end ProverAsm.Threads.Pool
