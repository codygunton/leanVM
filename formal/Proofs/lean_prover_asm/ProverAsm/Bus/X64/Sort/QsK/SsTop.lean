module

public import ProverAsm.Bus.X64.Sort.QsK.Head
public import ProverAsm.Bus.X64.Sort.Qs.Shrink
public import ProverAsm.Bus.X64.Sort.Rev16

/-!
# The small sort inlined in a quicksort: into the frame's top

Both monomorphs' small sorts (`QsK.SsUU`, `QsK.SsRng`) keep their scratch in the frame and, past their calls, see
the frame as its top `48` bytes, the pushes (`Qs.AtQ.shrink`). `to_top` takes a leaf there; with it the conditions on
the length the walks branch on (`ev_ultL`, `ev_eqL`) and `16 x` (`ev_shl4`). Both scratches start `776` bytes
below the frame's top, `824` below the entry's RSP (`sp`).
-/

namespace ProverAsm.Bus.X64.Sort.QsK

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-! ## The scratch -/

/-- The scratch: `824` bytes below the entry's RSP. -/
def sp (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 824

/-- Element `i` of an array of pairs at `a`. -/
abbrev el (a : BitVec 64) (i : Nat) : BitVec 64 := a + BitVec.ofNat 64 (16 * i)

/-- The pairs `L` at `a`. -/
abbrev EAt (d : MachineData) (a : BitVec 64) (L : List T) : Prop := ElemsAt PairAt 16 d.dmem a L

/-- The scratch, from the frame's top. -/
theorem sp_eq (m0 : MachineData) : rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofInt 64 (-776) = sp m0 := by
  rw [sp, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  congr 1

/-- The scratch's word `j`, from the frame's top. -/
theorem sp_w8 (m0 : MachineData) : rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofInt 64 (-768) = sp m0 + BitVec.ofInt 64 8 := by
  rw [← sp_eq, BitVec.add_assoc]
  congr 1

theorem sp_toNat {m0 : MachineData} (hS0 : 824 ≤ (rspOf m0).toNat) : (sp m0).toNat = (rspOf m0).toNat - 824 :=
  rsp_sub hS0

/-- The scratch's element `j` as a byte of the stack below the frame. -/
theorem sp_stack {m0 : MachineData} {S : Nat} (hS : 824 ≤ S) (hS0 : S ≤ (rspOf m0).toNat)
    (hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64) {j : Nat} (hj : 16 * j ≤ 776) :
    el (sp m0) j = rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 824 + 16 * j) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by rw [sp_toNat (by omega)]; omega), sp_toNat (by omega),
    toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-! ## Conditions on the length -/

section
variable [Kraken.Labels] {E : Env} {n : Nat}

theorem ev_ultL (h21 : E.vars 21 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) (c : Nat) (hc : c < 2 ^ 64) :
    (SBool.cmp .ult .W64 (.var 21) (.lit c)).eval E = decide (n < c) := by
  rw [ev_ult, ev_var, ev_lit, h21, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hc]

theorem ev_eqL (h21 : E.vars 21 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) (c : Nat) (hc : c < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.var 21) (.lit c)).eval E = decide (n = c) := by
  rw [ev_eq, ev_var, ev_lit, h21]
  by_cases h : n = c
  · subst h; simp
  · have : BitVec.ofNat 64 n ≠ BitVec.ofNat 64 c := fun he => h (by
      have := congrArg BitVec.toNat he
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hc] at this)
    simp [h, this]

/-- The walk's test `n ≤ c`. -/
theorem ev_leL (h21 : E.vars 21 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) (c : Nat) (hc : c < 2 ^ 64) :
    ((SBool.cmp .ult .W64 (.var 21) (.lit c)).or (SBool.cmp .eq .W64 (.var 21) (.lit c))).eval E = decide (n ≤ c) := by
  show ((SBool.cmp .ult .W64 (.var 21) (.lit c)).eval E || (SBool.cmp .eq .W64 (.var 21) (.lit c)).eval E) = _
  rw [ev_ultL h21 hn c hc, ev_eqL h21 hn c hc]
  by_cases h : n ≤ c
  · rw [decide_eq_true h]; rcases Nat.lt_or_eq_of_le h with h | h <;> simp [h]
  · rw [decide_eq_false h]; simp [show ¬n < c by omega, show n ≠ c by omega]

/-- `16 x`. -/
theorem ev_shl4 {x : Sym} {h : Nat} (hx : x.eval E = BitVec.ofNat 64 h) (hh : h < 2 ^ 60) :
    (Sym.bin .shl .W64 x (.lit 4)).eval E = BitVec.ofNat 64 (16 * h) := by
  show BinOp.apply .shl .W64 (x.eval E) (BitVec.ofNat 64 4) = _
  rw [ProverAsm.Bus.X64.Sort.shl4, hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

end

/-! ## Into the frame's top -/

section
variable [Host] {s : Shape} {Le : T → T → Prop} {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List T}
  {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **A leaf into the frame's top**: at a cut of the whole frame `T` (one region, the frame), whose edge from the leaf
checks, then seen with the frame's top `48` bytes as the frame. -/
theorem to_top {A T : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} (hpre : Pre Le rt S L σ xs m0)
    (hS : s.F ≤ S) (hA : AtK s k S σ xs m0 A P g st) (hA0 : A.rs[0]? = some (17, s.F + 8))
    (hAd : ∀ q ∈ A.dirty, q = (0, 0, s.F)) {st' : MachineState} {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + T.i))
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 (σOf T Sy) A T 1 Sy lim = true) (hl : LimOk 16 s.F xs m0 A g lim)
    (hT : T.rs = rs0 s) (hTd : T.dirty = frD s) (hTa : T.aliases = []) (hTb : T.bounds = []) (h48 : 48 ≤ s.F)
    (hshr : ShrinkOk T s.F (s.F - 48) = true) {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP : P' (setG (gOf (σOf T Sy) (A.envAt k g st.data)) 17
      (gOf (σOf T Sy) (A.envAt k g st.data) 17 + BitVec.ofNat 64 (s.F - 48))) st'.data) :
    AtQ 16 48 k S σ xs m0 (shrinkC T (s.F - 48) 48) P' (setG (gOf (σOf T Sy) (A.envAt k g st.data)) 17
      (gOf (σOf T Sy) (A.envAt k g st.data) 17 + BitVec.ofNat 64 (s.F - 48))) st' := by
  have h17 : gOf (σOf T Sy) (A.envAt k g st.data) 17 = g 17 := by
    show (sv _ 17).eval _ = _; rw [sv_low2 hok (by decide)]; rfl
  have hT' : AtQ 16 s.F k S σ xs m0 T (fun _ _ => True) (gOf (σOf T Sy) (A.envAt k g st.data)) st' :=
    to_cut hpre hS hA hA0 hAd hm hpc hok hl (by rw [hT]; rfl) (by rw [hTd]; rfl) h17
      (fun r hr b n hb => by rw [Cut.regions_get, hT] at hb; match r, hr, hb with | r + 1, _, hb => cases hb)
      (fun r r2 b n b2 n2 hr _ _ hb => by rw [Cut.regions_get, hT] at hb; match r, hr, hb with | r + 1, _, hb => cases hb)
      (fun q hq => by rw [hTa] at hq; cases hq) (fun q hq => by rw [hTb] at hq; cases hq) trivial
  exact AtQ.shrink hpre hS h48 hT' hshr hP

end

end

end ProverAsm.Bus.X64.Sort.QsK
