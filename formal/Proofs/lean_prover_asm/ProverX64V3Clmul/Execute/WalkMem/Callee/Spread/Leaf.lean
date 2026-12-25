module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Regions
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.EndLeaves
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.EraseKit

/-!
# `Mem::spread` (x86-64): what a walk's leaf keeps and writes

- `findWrite_none`, `word_kept`: a word no write of the leaf covers keeps its value;
- `word_written`: a word a leaf writes whole;
- `written_sub`: the bytes a leaf writes, on the frame below the pushes or in regions given;
- `SInv.leaf`: the invariant at a leaf whose writes are `spread`'s;
- `Saved0.kept`, `VFrame.kept`: the frame's words a leaf does not write;
- `pops_saved`: the pushed registers popped (`popsOk`) are the entry's;
- `load_ret_entry`: the return address in the frame is the entry's.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' scratchRet_iff scratch_iff toNat_sub_of_le
  toNat_add_of_lt)
open ProverX64V3Clmul.Execute.SegWalk (inRange_of_lt errBytes)

public section

/-- No write of `ws` to region `r` covers byte `i`. -/
theorem findWrite_none {r i : Nat} :
    ∀ {ws : List Write}, (∀ w ∈ ws, w.r = r → w.off + w.n ≤ i ∨ i < w.off) → findWrite r i ws = none
  | [], _ => rfl
  | w :: ws, h => by
    rw [findWrite_cons, ite_neg fun ⟨hr, h1, h2⟩ ↦ by
      rcases h w List.mem_cons_self hr with h3 | h3 <;> omega]
    exact findWrite_none fun w' hw' ↦ h w' (List.mem_cons_of_mem _ hw')

variable [Kraken.Labels] {env : Env} {S : SState} {st : MachineData}

/-- **A word no write covers** keeps the value it had in `env.mem0`. -/
theorem word_kept (hm : Match env S st) {r : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) {o n v : Nat} (hon : o + n ≤ sz)
    (hw : ∀ w ∈ S.mem, w.r = r → w.off + w.n ≤ o ∨ o + n ≤ w.off)
    (hv : WordAt env.mem0 (b + BitVec.ofNat 64 o) n v) : WordAt st.dmem (b + BitVec.ofNat 64 o) n v :=
  WordAt.of_agree hv fun i hi ↦ by
    rw [addr_add, hm.mem r b sz hb (o + i) (by omega), memByte,
      findWrite_none fun w hw' hr ↦ (hw w hw' hr).imp (by omega) (by omega)]

/-- **A word a leaf writes whole**: the value's low bytes. -/
theorem word_written (hm : Match env S st) {r : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) {o : Nat} (hle : o + 8 ≤ sz) {v : Sym}
    (hw : ∀ i < 8, findWrite r (o + i) S.mem = some (v, i)) :
    WordAt st.dmem (b + BitVec.ofNat 64 o) 8 (v.eval env).toNat :=
  ProverAsm.Runtime.X64.Reserve.wordAt_of_bytes fun i hi ↦ by
    have := hm.bytesAt_write hb hle hw i (by simpa using hi)
    simpa using this

variable {c : SCtx} {s : St} {tmp : List Region}

/-- **The bytes a leaf writes**: on the frame below the pushes, or in regions whose bytes are
`R`'s. -/
theorem written_sub (hP : c.Pre) (hwf : env.WFRo) (h0 : env.regions[0]? = some (c.F, frameBytes))
    {R : BitVec 64 → Prop}
    (hok : ∀ w ∈ S.mem, (w.r = 0 ∧ w.off + w.n ≤ 352) ∨
      ∃ b n, env.regions[w.r]? = some (b, n) ∧ w.off + w.n ≤ n ∧ ∀ q, InRange b n q → R q)
    {p : BitVec 64} (hp : Written env S p) : scratch c.m0 c.T p ∨ R p := by
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hp
  have hnw := hwf.noWrap _ _ _ hb
  rcases hok w hw with ⟨hr, hn⟩ | ⟨b', n, hb', hn, hR⟩
  · rw [hr, h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    left
    have hT := hP.1.rt.1.1
    have hF := hP.F_toNat
    have e : c.T = c.S + 352 := rfl
    rw [scratch_iff hT]
    omega
  · rw [hb'] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact .inr (hR p ((Sym.inRange_iff hnw).mpr ⟨by omega, by omega⟩))

/-- **The invariant at a leaf** of a walk from a state of the invariant, whose writes are on the
frame below the pushes, in `spread`'s own blocks or in the result. -/
theorem SInv.leaf {st0 : MachineData} (h : SInv c s tmp st0) (hP : c.Pre) (hwf : env.WFRo)
    (h0 : env.regions[0]? = some (c.F, frameBytes)) (hmem0 : env.mem0 = st0.dmem)
    (hm : Match env S st)
    (hok : ∀ w ∈ S.mem, (w.r = 0 ∧ w.off + w.n ≤ 352) ∨ ∃ b n, env.regions[w.r]? = some (b, n) ∧
      w.off + w.n ≤ n ∧ ∀ q, InRange b n q → InRegions tmp q ∨ InRange c.out errBytes q)
    (hdf : st.df = false) : SInv c s tmp st := by
  refine h.write hP (W' := Written env S) (fun p hp ↦ ?_) (hmem0 ▸ hm.kept_ro hwf)
    (hmem0 ▸ hm.sameOutside_ro hwf) hdf
  rcases written_sub hP hwf h0 hok hp with h1 | h1
  · exact .inl h1
  · exact .inr h1

omit [Kraken.Labels] in
/-- A frame offset as an address past the frame's base. -/
theorem frame_off_add (F : BitVec 64) (o i : Nat) :
    F + BitVec.ofNat 64 (o + i) = F + BitVec.ofNat 64 o + BitVec.ofNat 64 i := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

/-- **The pushed registers and the return address**, at a leaf that writes neither. -/
theorem Saved0.kept (hm : Match env S st) (h0 : env.regions[0]? = some (c.F, frameBytes))
    (hw : ∀ w ∈ S.mem, w.r = 0 → w.off + w.n ≤ 304) (hs : Saved0 c env.mem0) :
    Saved0 c st.dmem := by
  refine ⟨fun j hj ↦ word_kept hm h0 (by unfold frameBytes; omega)
    (fun w hw' hr ↦ .inl (by have := hw w hw' hr; omega)) (hs.1 j hj), fun i hi ↦ ?_⟩
  rw [hm.mem 0 c.F frameBytes h0 (352 + i) (by unfold frameBytes; omega), memByte,
    findWrite_none fun w hw' hr ↦ .inl (by have := hw w hw' hr; omega)]
  exact hs.2 i hi

/-- **`v`'s lanes**, at a leaf that does not write them. -/
theorem VFrame.kept (hm : Match env S st) (h0 : env.regions[0]? = some (c.F, frameBytes))
    (hw : ∀ w ∈ S.mem, w.r = 0 → w.off + w.n ≤ 80 ∨ 104 ≤ w.off) (hs : VFrame c env.mem0) :
    VFrame c st.dmem := by
  have k : ∀ o, 80 ≤ o → o + 8 ≤ 104 → ∀ v, WordAt env.mem0 (c.F + BitVec.ofNat 64 o) 8 v →
      WordAt st.dmem (c.F + BitVec.ofNat 64 o) 8 v := fun o h1 h2 v hv ↦
    word_kept hm h0 (by unfold frameBytes; omega)
      (fun w hw' hr ↦ (hw w hw' hr).imp (by omega) (by omega)) hv
  exact ⟨k 96 (by decide) (by decide) _ hs.1, k 88 (by decide) (by decide) _ hs.2.1,
    k 80 (by decide) (by decide) _ hs.2.2⟩

/-- **The pushed registers, popped**, are the entry's. -/
theorem pops_saved (hm : Match env S st) (hb0 : env.base 0 = c.F) (hsv : Saved0 c env.mem0)
    (hp : popsOk S = true) : ∀ r, calleeSaved r = true → reg st r = reg c.m0 r := by
  have pop : ∀ j (hj : j < 6), S.reg (pushed[j]'(by simp [pushed]; omega)) =
      some (.load 0 (304 + 8 * j) 8) →
      reg st (pushed[j]'(by simp [pushed]; omega)) = reg c.m0 (pushed[j]'(by simp [pushed]; omega)) := by
    intro j hj hS
    have hw := hsv.1 j hj
    rw [← hb0] at hw
    refine (hm.regs _ _ hS).trans ?_
    show env.load 0 (304 + 8 * j) 8 = _
    rw [ProverAsm.Runtime.X64.Reserve.load_wordAt hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [popsOk, Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hp
  intro r hr
  cases r
  all_goals first
    | exact absurd hr (by decide)
    | exact pop 0 (by decide) h1
    | exact pop 1 (by decide) h2
    | exact pop 2 (by decide) h3
    | exact pop 3 (by decide) h4
    | exact pop 4 (by decide) h5
    | exact pop 5 (by decide) h6

/-- **The return address in the frame** is the entry's. -/
theorem load_ret_entry (hP : c.Pre) (hb0 : env.base 0 = c.F) (hsv : Saved0 c env.mem0) :
    Int64.ofBitVec (env.load 0 352 8) = retOf c.m0 := by
  have hT := hP.1.rt.1.1
  have htop := hP.1.rt.1.2.1
  have hget : ∀ j < 8, c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j) =
      some ((c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j)).getD 0) := fun j hj ↦ by
    have := (hP.stack0 (p := rspOf c.m0 + BitVec.ofNat 64 j) (by
      rw [scratchRet_iff hT htop, toNat_add_of_lt (by omega)]; omega)).1
    revert this
    cases c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j) <;> simp
  rw [retOf, loadInt_of_get? _ _ 8 _ hget, Option.getD_some]
  unfold Env.load
  congr 3
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  rw [hb0, hsv.2 j hj]

omit [Kraken.Labels] in
/-- The entry's RSP is the frame's `352`. -/
theorem SCtx.F_add (c : SCtx) (i : Nat) :
    c.F + BitVec.ofNat 64 (352 + i) = rspOf c.m0 + BitVec.ofNat 64 i := by
  unfold SCtx.F
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

omit [Kraken.Labels] in
/-- **The return address**: a state at the entry's RSP whose bytes there are the frame's
`352`, as at the entry. -/
theorem retOf_entry {m : MachineData} (hrsp : rspOf m = rspOf c.m0) (hsv : Saved0 c m.dmem) :
    retOf m = retOf c.m0 :=
  ProverX64V3Clmul.Runtime.retOf_congr hrsp fun j hj ↦ by
    have := hsv.2 j hj
    rwa [c.F_add] at this

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
