module

public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Facts
public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Walks
public import ProverAsm.Bus.X64.Sort.Qs.Tails
public import ProverAsm.Bus.X64.Sort.Rev16

/-!
# `quicksort<(usize, usize)>`'s small sort: from `ss`

`ss_step`: below `2` elements the return, the slice sorted as it is; below `8`, `s2`, the frame seen as its top
(`Qs.AtQ.shrink`) and the scratch's `[0]` and `[h]` born; from `16`, the first `sort8_stable` call; from `8`, the
inlined `sort4_stable`s at `357`.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs ProverAsm.Bus.X64.Sort.SmallP
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverX64V3Clmul.Std.UsizeUsizeLt6

set_option Elab.async false

@[expose] public section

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

end

/-! ## Addresses -/

/-- The scratch, from the frame's top. -/
theorem sp_eq (m0 : MachineData) : rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofInt 64 (-776) = sp m0 := by
  rw [sp, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  congr 1

/-- The scratch's word `j`, from the frame's top. -/
theorem sp_w8 (m0 : MachineData) : rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofInt 64 (-768) = sp m0 + BitVec.ofInt 64 8 := by
  rw [← sp_eq, BitVec.add_assoc]
  congr 1

/-- RSP, from the frame's top: `16` below the scratch. -/
theorem rsp_eq (m0 : MachineData) :
    rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofInt 64 (-792) + BitVec.ofNat 64 16 = sp m0 := by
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

section
variable [Kraken.Labels] {E : Env}

/-- `16 x`. -/
theorem ev_sh4 {x : Sym} {h : Nat} (hx : x.eval E = BitVec.ofNat 64 h) (hh : h < 2 ^ 60) :
    (sh4 x).eval E = BitVec.ofNat 64 (16 * h) := by
  show BinOp.apply .shl .W64 (x.eval E) (BitVec.ofNat 64 4) = _
  rw [ProverAsm.Bus.X64.Sort.shl4, hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

end

/-! ## The return -/

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-- At `ss`, unpacked. -/
theorem pss_elim (hpre : Pre LexLe rt S L σ xs m0) {d : MachineData} (h : PSs LexLe rt S σ xs m0 g d) :
    ∃ σc pre cur, d.df = false ∧ cur.length < 33 ∧ RtNow 16 rt S σ xs m0 σc d ∧
      EAt d (reg m0 .rdi) pre ∧ EAt d (vC m0 pre) cur ∧ (pre ++ cur).Perm xs ∧ Model.Sort.Done LexLe pre cur ∧
      g 20 = vC m0 pre ∧ g 21 = BitVec.ofNat 64 cur.length := by
  obtain ⟨hdf, h33, σc, pre, cur, hrt, hv, hp, hd, h20, h21⟩ := h
  have hlb := len_bound hpre
  have hl : pre.length + cur.length = xs.length := by simpa using hp.length_eq
  have h33' : cur.length < 33 := by
    rw [h21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h33
    exact h33
  obtain ⟨h1, h2⟩ := ElemsAt.append.mp hv
  exact ⟨σc, pre, cur, hdf, h33', hrt, h1, by simpa [vC, off] using h2, hp, hd, h20, h21⟩

/-- **A leaf into the frame's top**: at a cut of the whole frame `T` (`frOnly`), whose edge from the leaf checks, then
seen with the frame's top as the frame. -/
theorem to_top {A T : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} (hpre : Pre LexLe rt S L σ xs m0)
    (hS : uu.F ≤ S) (hA : AtK uu k S σ xs m0 A P g st) (hA0 : A.rs[0]? = some (17, uu.F + 8))
    (hAd : ∀ q ∈ A.dirty, q = (0, 0, uu.F)) {st' : MachineState} {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + T.i))
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 (σOf T Sy) A T 1 Sy lim = true) (hl : LimOk 16 uu.F xs m0 A g lim)
    (hT : T.rs = rs0 uu) (hTd : T.dirty = frD uu) (hTa : T.aliases = []) (hTb : T.bounds = [])
    (hshr : ShrinkOk T uu.F dF = true) {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP : P' (setG (gOf (σOf T Sy) (A.envAt k g st.data)) 17
      (gOf (σOf T Sy) (A.envAt k g st.data) 17 + BitVec.ofNat 64 dF)) st'.data) :
    AtQ 16 F' k S σ xs m0 (shrinkC T dF F') P' (setG (gOf (σOf T Sy) (A.envAt k g st.data)) 17
      (gOf (σOf T Sy) (A.envAt k g st.data) 17 + BitVec.ofNat 64 dF)) st' := by
  have h17 : gOf (σOf T Sy) (A.envAt k g st.data) 17 = g 17 := by
    show (sv _ 17).eval _ = _; rw [sv_low2 hok (by decide)]; rfl
  have hT' : AtQ 16 uu.F k S σ xs m0 T (fun _ _ => True) (gOf (σOf T Sy) (A.envAt k g st.data)) st' :=
    to_cut hpre hS hA hA0 hAd hm hpc hok hl (by rw [hT]; rfl) (by rw [hTd]; rfl) h17
      (fun r hr b n hb => by rw [Cut.regions_get, hT] at hb; match r, hr, hb with | r + 1, _, hb => cases hb)
      (fun r r2 b n b2 n2 hr _ _ hb => by rw [Cut.regions_get, hT] at hb; match r, hr, hb with | r + 1, _, hb => cases hb)
      (fun q hq => by rw [hTa] at hq; cases hq) (fun q hq => by rw [hTb] at hq; cases hq) trivial
  exact AtQ.shrink hpre hS (by decide) hT' hshr hP

end

end

end ProverAsm.Bus.X64.Sort.QsK.SsUU
