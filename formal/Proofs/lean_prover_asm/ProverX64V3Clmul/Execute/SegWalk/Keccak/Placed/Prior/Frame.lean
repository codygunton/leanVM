module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior.Start
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior.Obs

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the prior words: the observe's writes, as numbers

The observe piece over the placed write's state (`XP` at `m`, RSP `R`) writes only below `R + 64`:
the callees' stack, the return slot, the lanes at `48(%rsp)` (`wp_num`). So:

- `wp_cases`: its writes are the handler's callees' stack or frame bytes off the rows' area, in
  `fw`;
- `wp_frame_hi`: a frame byte from `R + 64` on is none of them;
- `wp_not_L`: no byte of `keccak_steps`' or the temporary blocks is one.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx WP)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt)
open LeanVM LeanVM.Parameters LeanVM.Semantics

public section

variable [Host] {c : OpCtx} {la : BitVec 64} {hk hk' : VecHdr} {ks : Array KeccakState}
  {lanes : KeccakState} {T : List Region} {σ1 : RtState} {h1 : SegHdrs} {s : SegMem GPow}
  {tb1 : Option GPowHdr} {m : MachineData}

/-- **The frame's numbers** at the state: the callees' stack below it, the frame not wrapping. -/
theorem pat_nums (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) :
    c.S + 8 ≤ c.R.toNat ∧ c.R.toNat + 2800 ≤ 2 ^ 64 ∧ (c.R - 8#64).toNat = c.R.toNat - 8 := by
  have hT := M.on.rt.1.1
  rw [M.rsp] at hT
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 := toNat_sub_of_le (S := 8) (by omega)
  have hnw : NoWrap (frameReg c.R).1 (frameReg c.R).2 := M.frame.noWrap
  unfold NoWrap frameReg frameRegBytes at hnw
  dsimp only at hnw
  rw [e8] at hnw
  exact ⟨hT, by omega, e8⟩

/-- A range at `R + o` inside the frame, as numbers. -/
theorem pat_inR (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) {o n : Nat} (hon : o + n < 2800)
    {p : BitVec 64} :
    InRange (c.R + BitVec.ofNat 64 o) n p ↔ c.R.toNat + o ≤ p.toNat ∧ p.toNat < c.R.toNat + o + n := by
  obtain ⟨-, htop, -⟩ := pat_nums M
  rw [ProverX64V3Clmul.KeccakGkr.inRange_num (toNat_add_of_lt (by omega)) (by omega)]

/-- The frame, as numbers. -/
theorem pat_inFrame (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) {p : BitVec 64} :
    InRange (frameReg c.R).1 (frameReg c.R).2 p ↔
      c.R.toNat - 8 ≤ p.toNat ∧ p.toNat < c.R.toNat + 2800 := by
  obtain ⟨hS, htop, e8⟩ := pat_nums M
  show InRange (c.R - 8#64) 2808 p ↔ _
  rw [ProverX64V3Clmul.KeccakGkr.inRange_num e8 (by omega)]
  omega

/-- The return slot, as numbers. -/
theorem pat_inSlot (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) {p : BitVec 64} :
    InRange (c.R - 8#64) 8 p ↔ c.R.toNat - 8 ≤ p.toNat ∧ p.toNat < c.R.toNat := by
  obtain ⟨hS, htop, e8⟩ := pat_nums M
  rw [ProverX64V3Clmul.KeccakGkr.inRange_num e8 (by omega)]
  omega

/-- The callees' stack from a machine at RSP `R`, as numbers. -/
theorem pat_inScratch (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) {d : MachineData}
    (hd : rspOf d = c.R) {p : BitVec 64} :
    scratchRet d (c.S + 8) p ↔ c.R.toNat - (c.S + 8) ≤ p.toNat ∧ p.toNat < c.R.toNat + 8 := by
  obtain ⟨hS, htop, -⟩ := pat_nums M
  rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by rw [hd]; omega) (by rw [hd]; omega), hd]

/-- The rows' area, as numbers. -/
theorem pat_inRows (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) {p : BitVec 64}
    (hp : rowsArea c.R p) : c.R.toNat + 1152 ≤ p.toNat ∧ p.toNat < c.R.toNat + 1456 :=
  (pat_inR M (o := 1152) (n := 304) (by decide)).1 (by
    have := rowsArea_wide hp
    exact this)

/-- **The observe's writes, as numbers**: the callees' stack, the return slot and the 8 bytes at
`R` (`scratchRet`), the lanes at `48(%rsp)`. -/
theorem wp_num (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) {t : Nat}
    {ex : List (Nat × BitVec 64)} {p : BitVec 64} (hp : WP (XP c σ1 h1 s tb1 m t ex) fr p) :
    (c.R.toNat - (c.S + 8) ≤ p.toNat ∧ p.toNat < c.R.toNat - 8) ∨
      (c.R.toNat - 8 ≤ p.toNat ∧ p.toNat < c.R.toNat + 8) ∨
      (c.R.toNat + 48 ≤ p.toNat ∧ p.toNat < c.R.toNat + 64) := by
  obtain ⟨hS, htop, -⟩ := pat_nums M
  rcases hp with h | h | ⟨q, hq, h⟩
  · have := (pat_inScratch M (d := m) M.rsp).1 h
    by_cases hlo : p.toNat < c.R.toNat - 8
    · exact .inl ⟨this.1, hlo⟩
    · exact .inr (.inl ⟨by omega, by omega⟩)
  · have := (pat_inSlot M).1 h
    exact .inr (.inl ⟨this.1, by omega⟩)
  · rw [List.mem_singleton.1 hq] at h
    exact .inr (.inr ((pat_inR M (o := 48) (n := 16) (by decide)).1 h))

/-- **The observe's writes are the handler's**: the callees' stack below the frame at the entry, or
frame bytes off the rows' area. -/
theorem wp_cases (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) {t : Nat}
    {ex : List (Nat × BitVec 64)} {p : BitVec 64} (hp : WP (XP c σ1 h1 s tb1 m t ex) fr p) :
    scratchRet c.m0 (c.S + 8) p ∨
      (InRange (frameReg c.R).1 (frameReg c.R).2 p ∧ ¬ rowsArea c.R p) := by
  obtain ⟨hS, htop, -⟩ := pat_nums M
  have hR0 : rspOf c.m0 = c.R := M.entry.1
  rcases wp_num M hp with h | h | h
  · exact .inl ((pat_inScratch M hR0).2 ⟨h.1, by omega⟩)
  all_goals
    refine .inr ⟨(pat_inFrame M).2 ⟨by omega, by omega⟩, fun hr ↦ ?_⟩
    have := pat_inRows M hr
    omega

/-- **A frame byte from `R + 64` on** is none of the observe's writes. -/
theorem wp_frame_hi (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) {t : Nat}
    {ex : List (Nat × BitVec 64)} {p : BitVec 64} (hp : c.R.toNat + 64 ≤ p.toNat) :
    ¬ WP (XP c σ1 h1 s tb1 m t ex) fr p := fun h ↦ by
  rcases wp_num M h with h | h | h <;> omega

/-- **A frame byte the observe writes is one the handler writes** (`fw`), but the segment's word
at `R`. -/
theorem wp_fw (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) {t : Nat}
    {ex : List (Nat × BitVec 64)} {p : BitVec 64} (hp : WP (XP c σ1 h1 s tb1 m t ex) fr p)
    (hf : InRange (frameReg c.R).1 (frameReg c.R).2 p)
    (hR : ¬ (c.R.toNat ≤ p.toNat ∧ p.toNat < c.R.toNat + 8)) : fw c p := by
  have hfr := (pat_inFrame M).1 hf
  rcases wp_num M hp with h | h | h
  · omega
  · exact .inl ((pat_inSlot M).2 ⟨h.1, by omega⟩)
  · exact .inr ⟨(48, 24), by decide, (pat_inR M (o := 48) (n := 24) (by decide)).2 ⟨h.1, by omega⟩⟩

omit [Host] in
/-- **The segment's word at `R`, byte by byte**: two memories holding it agree there. -/
theorem segW_bytes {d d' : DataMem} {R sa : BitVec 64} (h : WordAt d R 8 sa.toNat)
    (h' : WordAt d' R 8 sa.toNat) {i : Nat} (hi : i < 8) :
    d'.get? (R + BitVec.ofNat 64 i) = d.get? (R + BitVec.ofNat 64 i) := by
  rw [get?_of_wordAt h hi, get?_of_wordAt h' hi]

/-- A frame byte from `R` to `R + 8` is `R + i`. -/
theorem pat_R_off (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) {p : BitVec 64}
    (h : c.R.toNat ≤ p.toNat ∧ p.toNat < c.R.toNat + 8) :
    ∃ i < 8, p = c.R + BitVec.ofNat 64 i := by
  obtain ⟨-, htop, -⟩ := pat_nums M
  refine ⟨p.toNat - c.R.toNat, by omega, BitVec.eq_of_toNat_eq ?_⟩
  rw [toNat_add_of_lt (by omega)]
  omega

/-- **The observe's writes are none of `keccak_steps`' bytes or the temporary blocks'.** -/
theorem wp_not_L (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) {t : Nat}
    {ex : List (Nat × BitVec 64)} {b : Region} (hb : b ∈ (la, 24) :: hk'.block lanesBytes ++ T)
    {p : BitVec 64} (hp : InRange b.1 b.2 p) : ¬ WP (XP c σ1 h1 s tb1 m t ex) fr p := fun h ↦
  M.not_W hb hp (by
    rcases wp_cases M h with h | h
    · exact .inl h
    · exact .inr h.1)

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior
