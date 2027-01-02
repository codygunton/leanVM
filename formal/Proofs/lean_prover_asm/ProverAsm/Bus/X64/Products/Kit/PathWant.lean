module

public import ProverAsm.Bus.X64.Products.Kit.Path
public import ProverAsm.Bus.X64.Products.Kit.Want
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Heavy

/-!
# A walk of a stretch, by what is wanted of its leaves

`Path.want` is `want_walk` for a stretch (`Path`): a path may write the block `c`, which the stretch does not hold, besides the frame.
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products.RowText ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option Elab.async false

@[expose] public section

/-- The path leaves the register as it was. -/
def keeps (r : Reg64) (w : Want) : Bool := w.regs.any fun p ↦ decide (p.1 = r) && decide (p.2 = .reg r)

/-- **The wanted paths stay in the stretch**: each that goes on leaves RBP and R13 as they were, and writes the ranges `L` of the frame. -/
def stays (L : List (Nat × Nat)) (ws : List Want) : Bool := ws.all fun w ↦ w.dead || (keeps .rbp w && keeps .r13 w && within w.wr L)

end

public section

variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)} {m0 : MachineData}
  {ps : BitVec 64} {t : PsArgs} {L : List (Nat × Nat)} {hold : List (BitVec 64 × Nat)} {h0 : MachineData} {lines : Nat → BitVec 64 × Nat} {l1 l2 : List (BitVec 64 × Nat)} {pv : VecHdr}
  {sp : Sponge} {bytes : List UInt8} {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {s0 st : MachineState} {R : MachineState → Prop} {rs : List (BitVec 64 × Nat)}

local notation "Path'" => Path rt S σ T pool wp tb cell sc blocks W m0 ps t

/-- **A walk of the stretch by its wants.** The path may write the block `c`; off it and off the stack the memory is as before. -/
theorem Path.want (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hps : PsIn rw ps t) (P : Path' L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) {code : List Directive} (hpl : Placed code k)
    {jt : List (Nat × Nat)} {cuts : List Nat} {ws : List Want} (hw : walkOk code jt cuts A ws = true) (hst : stays L ws = true) (hrs : A.regions g = frameReg m0 :: rs) (hr : ∀ r ∈ rs, Seen S m0 st.data.dmem r)
    (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hpc : st.pc = Host.addrOf (k + A.i)) (hregs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hwords : ∀ w ∈ A.words, ByteWord st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k g st.data)))
    (hlab : ∀ p ∈ A.labels, (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hal : ∀ p ∈ A.aliases, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k g st.data) p.2 (st.data.zmms.get512 p.1)) (hb : ∀ p ∈ A.bounds, (p.1.eval (A.envAt k g st.data)).toNat < p.2)
    {c : BitVec 64 × Nat} (hc : (ws.all fun w ↦ w.wrR.isEmpty) = true ∨ c ∈ l1 ++ l2 ∧ c ∉ hold)
    (hown : ∀ w ∈ ws, ∀ p ∈ w.wrR, ∀ b n, (A.regions g)[p.1]? = some (b, n) → ∀ q, InRange b n q → InRange c.1 c.2 q) (hs : Reaches s0 st)
    (cont : AllOf (fun w ↦ ∀ st', Got rt S σ T pool wp tb cell sc blocks W m0 σ' lines (l1 ++ pv.block 1 ++ l2) A g k st.data w st' → Reaches s0 st' →
      (w.dead = false → Path' L hold h0 lines (if w.call then depth m0 + 8 else depth m0) l1 l2 σ' pv sp bytes st'.data ∧
        ∀ q, ¬ scratchRet m0 S q → (w.wrR ≠ [] → ¬ InRange c.1 c.2 q) → st'.data.dmem.get? q = st.data.dmem.get? q) → Eventually (step1 Host.exe) R st') ws) :
    Eventually (step1 Host.exe) R st := by
  have mid : ∀ x ∈ l1 ++ l2, x ∈ l1 ++ pv.block 1 ++ l2 := fun x hx ↦ (List.mem_append.mp hx).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
  have hc' : ∀ w ∈ ws, w.wrR ≠ [] → c ∈ l1 ++ l2 ∧ c ∉ hold := fun w hw hne ↦ hc.resolve_left fun h ↦ hne (List.isEmpty_iff.mp (List.all_eq_true.mp h w hw))
  refine want_walk H P.kept hpl hw hrs hr hp hpc hregs hwords hlab hal hv hb (fun w hw' p hp' b n hb' q hq ↦ .inr ⟨c, mid c (hc' w hw' (List.ne_nil_of_mem hp')).1, hown w hw' p hp' b n hb' q hq⟩) hs
    (allOf_of_forall fun w hw' st' G hs' ↦ mem_of_allOf cont hw' st' G hs' fun hd ↦ ?_)
  obtain ⟨k1, f1, q1, r1, -, -⟩ := G.live hd
  have h1 := List.all_eq_true.mp hst w hw'
  rw [hd, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true] at h1
  have kr : ∀ {r : Reg64}, keeps r w = true → reg st'.data r = reg st.data r := fun {r} h ↦ by
    obtain ⟨p, hp', e⟩ := List.any_eq_true.mp h
    obtain ⟨e1, e2⟩ := Bool.and_eq_true _ _ ▸ e
    have := mem_of_allOf r1 hp'
    rw [of_decide_eq_true e1, of_decide_eq_true e2] at this
    exact this
  have s1 : ∀ q, ¬ scratchRet m0 S q → (w.wrR ≠ [] → ¬ InRange c.1 c.2 q) → st'.data.dmem.get? q = st.data.dmem.get? q := fun q h2 h3 ↦ q1 q h2 fun p hp' b n hb' hx ↦ by
    have hm : (b, n) ∈ A.regions g := List.mem_of_getElem? hb'
    have hfit := walkOk_fits hw w hw' p hp' b n hb'
    rw [hrs] at hm
    have hnw : NoWrap b n := (List.mem_cons.mp hm).elim (fun e ↦ by have := frameReg_wrap H; rw [← e] at this; exact this) fun h ↦ (hr _ h).noWrap
    exact h3 (List.ne_nil_of_mem hp') (hown w hw' p hp' b n hb' q ((inRange_iff hnw).mpr (by omega)))
  have hnd := own_nodup P.kept
  have pc : w.wrR ≠ [] → ∀ x ∈ pv.block 1, x ≠ c := fun hne x hx e ↦ by
    have h1 := List.nodup_append.mp hnd
    have h2 := List.nodup_append.mp h1.1
    exact (List.mem_append.mp (hc' w hw' hne).1).elim (fun h ↦ h2.2.2 c h x hx e.symm) fun h ↦ h1.2.2 x (List.mem_append_right _ hx) c h e
  refine ⟨⟨k1, (kr h1.1.1).trans P.rbp, (kr h1.1.2).trans P.r13, P.frame.into f1 h1.2, P.sub,
    P.own.trans fun b hb q hq ↦ s1 q (P.kept.own_stk H (P.mem hb) hq) fun hne hx ↦ (hc' w hw' hne).2 (own_eq P.kept (P.mem hb) (mid c (hc' w hw' hne).1) hq hx ▸ hb), ?_⟩, s1⟩
  refine ProverAsm.Bus.X64.Products.Frame.TranscriptIn.keep P.tr (fun q ⟨r, hr, hq⟩ ↦ ?_) (ProverAsm.Transcript.X64Tier.ProverStateAt.live P.tr.2)
  rcases ps_blocks hps hr with hr | hr
  · exact s1 q (fun hx ↦ H.stk_blocks hx (inl_reg ⟨r, hr, hq⟩)) fun hne hx ↦ P.kept.own_rw H (mid c (hc' w hw' hne).1) hx ⟨r, hr, hq⟩
  · have hm : r ∈ l1 ++ pv.block 1 ++ l2 := List.mem_append_left _ (List.mem_append_right _ hr)
    exact s1 q (P.kept.own_stk H hm hq) fun hne hx ↦ pc hne r hr (own_eq P.kept hm (mid c (hc' w hw' hne).1) hq hx)

end

end ProverAsm.Bus.X64.Products.Kit

#guard_axioms ProverAsm.Bus.X64.Products.Kit.Path.want
