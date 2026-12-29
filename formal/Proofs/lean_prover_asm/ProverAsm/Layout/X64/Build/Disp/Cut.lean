module

public import ProverAsm.Layout.X64.Build.Disp.End
public import ProverAsm.Layout.X64.Build.T.Past
public import ProverAsm.Layout.X64.Build.Front

/-!
# A dispatch between two cuts of the build (x86-64)

`kept_same`: two states along the build agree on the start's regions, but for the frame, the slot below it, `IN_TASK`
and what the build gave back.
-/

namespace ProverAsm.Layout.X64.Build.Disp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build.T

set_option Elab.async false

public section

section
variable [Host] {rt₀ rt : Runtime} {S : Nat} {σ0 σ σ' σ1 : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb
    : BitVec
    64} {sc : Scratches}
    {a : BuildArgs} {k : Nat}
  {m0 d d' : MachineData} {l l' l1 : Nat → BitVec 64 × Nat} {fr fr' : List (BitVec 64 × Nat)}
      {Ex Ex' : BitVec 64 → Prop} {q : BitVec 64}

/-- **Two states along the build agree** on a byte of the start's regions that is none of the frame, of the slot below
it, of `IN_TASK`, and of what the build gave back. -/
theorem kept_same (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ d)
    (P' : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l' fr' Ex' σ' d')
    (hq : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q) (hfr : ¬ InRegions fr q ∧ ¬ InRegions fr' q)
    (hEx : ¬ Ex q ∧ ¬ Ex' q)
      (hf : ¬ Fragment.InFrag m0 2888 q)
    (hit : ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) : d'.dmem.get? q = d.dmem.get? q := by
  have hs : ¬ scratch m0 S q := fun hs ↦ by
    have hb := (keep_off h hS8 hq).2.2
    have h1 := h.rtPre.1.1
    have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
    have hsb := Fragment.sub_toNat (x := rspOf m0) h1
    rw [h.frame.inFrag_iff] at hf
    unfold scratch at hs
    rw [Sym.inRange_iff (by rw [hsb]; omega), hsb] at hs hb
    omega
  have hx : ∀ {fr : List (BitVec 64 × Nat)} {Ex : BitVec 64 → Prop}, ¬ InRegions fr q → ¬ Ex q →
      ¬ (DispatchMem S σ0 pool wp T sc m0 q ∨ Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨
          InRegions fr q ∨ Ex q) :=
    fun hfr hEx hx ↦ hx.elim (keep_dispatch h hS8 hq hs) fun hx ↦ hx.elim hf fun hx ↦ hx.elim hit fun hx ↦
        hx.elim hfr hEx
  exact (P'.same q (hx hfr.2 hEx.2)).trans (P.same q (hx hfr.1 hEx.1)).symm

end

end

end ProverAsm.Layout.X64.Build.Disp
