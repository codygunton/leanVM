module

public import ProverAsm.Layout.X64.Build.Disp.Cut

/-!
# A cut at a later point of the build (x86-64)

`at_later`: from a cut `A` at an earlier state to a cut with `A`'s regions at any later state of the build: the
runtime
along the build (`PastL`) at both
states gives the regions, the words of the read-only regions, of the statics and of the execution (`statW A`), the
aliases and the bounds. The frame's words are added with `AtT.addWords`, new ghosts with `At2.update`.
-/

namespace ProverAsm.Layout.X64.Build.Disp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build.T

set_option Elab.async false

public section

/-- The words of `A` that stay along the build: none of the frame, of `IN_TASK` and of the build's blocks. -/
@[expose] def statW (ws : List Write) : List Write := ws.filter fun w ↦ !([0, 4] ++ blkR).contains w.r

/-- The ranges that change along the build. -/
@[expose] def chgL : List (Nat × Nat × Nat) := [(0, 0, 2896), (4, 0, 1), (20, 0, 864), (21, 0, 648),
    (23, 0, 16 * nCols)]

/-- `A` at another point, with the words that stay. -/
@[expose] def laterC (A : Cut2) (i : Nat) (regs : List (Reg64 × Sym)) (ret : Nat := 0) : Cut2 :=
  { A with i := i, regs := regs, words := statW A.words, vregs := [], ret := ret }

section
variable [Host] {rt₀ rt : Runtime} {S : Nat} {σ0 σ σ' : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb
    : BitVec 64}
    {sc : Scratches}
    {a : BuildArgs} {k : Nat}
  {m0 : MachineData} {l l' : Nat → BitVec 64 × Nat} {fr fr' : List (BitVec 64 × Nat)} {Ex Ex' : BitVec 64 → Prop}

theorem at_later (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {A : Cut2}
    {PA PB : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s st : MachineState} (hA : AtT k m0 A PA g s) (hrs : A.rs = rsE) (hAl : A.labels = labs1)
    (hB : BaseK (threadsOf cold T) k a tb (tb + addrOf inTaskDtpoffLabel) m0 g s.data)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ s.data)
    (P' : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l' fr' Ex' σ' st.data)
    (hEx : ∀ q, InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q → ¬ Ex q ∧ ¬ Ex' q)
    (hlv : ∀ x ∈ keptB g, Mapped st.data.dmem x.1 x.2)
    {i ret : Nat} {regs : List (Reg64 × Sym)} (hro : 0 ∉ A.ro ∧ 4 ∉ A.ro)
    (hok : moveOk { A with words := statW A.words } chgL = true)
    (hpc : st.pc = Host.addrOf (k + i)) (hregs : ∀ p ∈ regs, reg st.data p.1 = p.2.eval ((laterC A i regs ret).envAt k g
    st.data)) (hP : PB g st.data) :
    AtT k m0 (laterC A i regs ret) PB g st := by
  have hr0 : (A.regions g)[0]? = some (Fragment.fragBase m0, 2888 + 8) := Fragment.region0 hA (by rw [hrs]; rfl) s.data
  have h56 : g 56 = tb + addrOf inTaskDtpoffLabel := hB.base.2.2.2.1
  have hr4 : (A.regions g)[4]? = some (g 56, 1) := by rw [Cut.regions_get, hrs]; rfl
  have offR : ∀ {fr : List (BitVec 64 × Nat)} {q}, (∀ b ∈ fr, b ∈ a.taken) →
      InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q → ¬ InRegions fr q :=
    fun hs hq ⟨b, hb, hin⟩ ↦ keep_loose h hS8 hq (.inr ⟨b, hs b hb, hin⟩)
  refine At2.move (hA.words (ws := statW A.words) fun w hw ↦ (List.mem_filter.1 hw).1) (B := laterC A i regs ret) (C :=
      chgL) rfl rfl rfl rfl rfl rfl rfl rfl
    hok hpc hregs (fun r b n hb j hj hC ↦ ?_) (fun r b n hb j hj ↦ ?_) (KeptOff.rel fun _ hx _ ↦ absurd trivial hx)
    (fun q hq ↦ absurd (.inr (.inr (.inl trivial))) hq) hP
  · have hb : (A.regions g)[r]? = some (b, n) := hb
    have hnb := hA.wf.noWrap r b n hb
    have hbj : (b + BitVec.ofNat 64 j).toNat = b.toNat + j := toNat_add_ofNat _ _ (by omega)
    have hrn : ∀ {x : Nat × Nat × Nat} {j0 : Nat}, x ∈ chgL → x.2.1 = 0 → rsE[x.1]? = some (j0, x.2.2) → r ≠ x.1 :=
        fun {x j0} hx h0 hq he ↦ by
      subst he
      rw [Cut.regions_get, hrs, hq] at hb
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact hC x hx rfl ⟨by omega, hj⟩
    have n0 : r ≠ 0 := hrn (x := (0, 0, 2896)) (by simp [chgL]) rfl rfl
    have n4 : r ≠ 4 := hrn (x := (4, 0, 1)) (by simp [chgL]) rfl rfl
    have nb : r ∉ blkR := by
      simp only [blkR, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hrn (x := (20, 0, 864)) (by simp [chgL]) rfl rfl, hrn (x := (21, 0, 648)) (by simp [chgL]) rfl rfl,
        hrn (x := (23, 0, 16 * nCols)) (by simp [chgL]) rfl rfl⟩
    have hk := reg_kept hA hrs hAl hB (show (A.envAt k g s.data).regions[r]? = _ from hb) nb hj
    refine kept_same h hS8 P P' hk ⟨offR P.sub hk, offR P'.sub hk⟩ (hEx _ hk) (fun hf ↦ ?_) fun hf ↦ ?_
    · have hd := hA.wf.disjointOf 0 r _ _ _ _ hro.1 (Ne.symm n0) hr0 hb
      have hfb := Fragment.fragBase_toNat (m := m0) h.frame.1
      have := h.frame.inFrag_iff.1 hf
      have h8 := h.frame.1
      omega
    · have hd := hA.wf.disjointOf 4 r _ _ _ _ hro.2 (Ne.symm n4) hr4 hb
      have hn4 := hA.wf.noWrap 4 _ _ hr4
      rw [← h56, Sym.inRange_iff hn4] at hf
      omega
  · rcases reg_cls hA hrs hAl hB (show (A.envAt k g s.data).regions[r]? = _ from hb) hj with hk | ⟨x, hx, hin⟩
    · exact P'.kept _ (fun hx ↦ keep_loose h hS8 hk (loose_mono P'.sub hx)) (keep_off h hS8 hk).2.1
    · exact BarFix.mapped (hlv x hx) hin

end

end

#guard_axioms ProverAsm.Layout.X64.Build.Disp.at_later

end ProverAsm.Layout.X64.Build.Disp
