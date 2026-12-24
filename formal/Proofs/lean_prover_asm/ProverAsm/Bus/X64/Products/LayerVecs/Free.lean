module

public import ProverAsm.Bus.X64.Products.LayerVecs.Regs

/-!
# `drop_glue::<[Vec<Vec<F192>>; 3]>`: a call of `free`

`free_leaf`: a call leaf of `free` on a live block of the glue's outer memory, from a cut with the
frame of 48 bytes, to the cut after the call with no new region. The runtime takes the block back:
it leaves the live blocks (`List.erase`).
-/

namespace ProverAsm.Bus.X64.Products.LayerVecs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Statement.TranscriptTier (VecHdr NotOwned BlocksLive)
open ProverAsm.Commit.X64.Finish
open ProverAsm.Bus.X64.Coarsen (df_leaf)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {vs : List VecHdr} {m0 : MachineData}

/-- **A call of `free`** on the live block `(q, n)` of the outer memory. -/
theorem free_leaf (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) (hfree : FreeSpec rt Sr) (hSr : Sr + 48 ≤ S)
    {kx : Nat} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 : MachineState} {Sy : SState} (hA : AtX k σ0 S vs m0 kx A P g st)
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      RegOk σ0 S m0 (Xk (hsOf m0) vs kx) 48 b n)
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" B.i))
    {σ : List (Nat × Sym)} {p : Nat} (hok : callOk2 σ [] [] A B p Sy [(0, 0, 48)] [] [] = true)
    (hws : writesWithin Sy [(0, 0, 48)] = true) (hp : B.rs.length ≤ p) (hrs0 : A.rs[0]? = some (17, 56))
    (hcv : (A.dirty ++ [(0, 0, 48)] ++ []).all (covered σ (exOf [] []) A B) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) {x : Sym} (hrdi : Sy.reg .rdi = some x) {q : BitVec 64} {n : Nat}
    (hx : x.eval (A.envAt k g st.data) = q) {σr : RtState} (hσ : RtIn rt σ0 m0 (Xk (hsOf m0) vs kx) σr st.data)
    (hdf : st.data.df = false) (hlive : (q, n) ∈ σr.live) (hmap : Mapped m0.dmem q n)
    (hnw : NoWrap q n) (hXq : ∀ a, InRange q n a → Xk (hsOf m0) vs kx a)
    (hal : ∀ d2 : MachineData, ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2) =
      (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : B.bounds = [])
    (hP : ∀ (d2 : MachineData) (σ1 : RtState), RtIn rt σ0 m0 (Xk (hsOf m0) vs kx) σ1 d2 →
      σ1.live = σr.live.erase (q, n) → d2.df = false → P' (gC σ [] [] (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe)
      (fun st2 => AtX k σ0 S vs m0 kx B P' (gC σ [] [] (A.envAt k g st.data) st2.data) st2) st1 := by
  have hS : 48 ≤ S := by omega
  have hrt := pre_rt hpre
  have hX : ∀ a, Xk (hsOf m0) vs kx a → ¬scratchRet m0 S a := fun a h => xk_off hpre h
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hb0 : (A.envAt k g st.data).regions[0]? = some (g 17, 56) := regions_rs hrs0
  have hrsp1 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 48 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0, base17 hA]
    exact BitVec.add_zero _
  have hrdi1 : reg st1.data .rdi = q := (hm.regs .rdi x hrdi).trans hx
  have hσ1 := rtIn_leaf hrt hS hX hA hreg hm (lim := [(0, 0, 48)]) hws
    (by simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]; rw [sizeAt_of (c := A.toCut)
      (g := g) (regions_rs hrs0)]; decide)
    (got_not_frame hrt hS hA hrs0 (by decide)) hσ
  have hPc := ProverAsm.Commit.X64.Finish.callee_rtPre hrt hX hSr hrsp1 hk0 hσ1
  have hq0 : q ≠ 0 := (hσ1.2.1.2.2 _ hlive).2.2.1
  refine Eventually.mono (At2.call hA hm hpc (hfree σr n)
    ⟨⟨hPc, .inr ⟨hrdi1 ▸ hlive, hrdi1 ▸ hmap.of_kept hk0, hrdi1 ▸ hnw⟩⟩, (df_leaf hm).trans hdf⟩ rfl
    (σ := σ) (res := []) (resM := []) (p := p) (lim := [(0, 0, 48)]) (clim := []) (cp := [])
    (Rc := fun a => σr.own a ∨ scratch st1.data Sr a ∨ InRange q n a ∨ (st1.data.dmem.get? a).isNone)
    (B := B) (H' := fun _ _ => False) (P' := P') hok ?_) fun st2 h => h
  intro st2 ⟨⟨σ1, hal1⟩, hdf2⟩
  rw [hrdi1] at hal1
  obtain ⟨-, hp1, hl1⟩ : q ≠ 0 ∧ RtPost rt Sr σr σ1 (InRange q n) st1.data st2.data ∧
      σ1.live = σr.live.erase (q, n) := by
    rcases hal1 with ⟨h0, -, -⟩ | h
    · exact absurd h0 hq0
    · exact h
  refine ⟨CallEff.of_rtpost hp1 hk0
      (fun a h => (hσ1.2.2.2 a h).elim (fun h => .inl (.inl h)) fun h => h.elim .inr fun h => .inl (.inr (.inr h)))
      (fun a h => .inl (ProverAsm.Commit.X64.Finish.callee_out (X := Xk (hsOf m0) vs kx) hrt hSr hrsp1 h).1)
      (fun a h => .inl (.inr (.inr (hXq a h))))
      (fun r b sz hr i hi => hk1 _ (hA.wf.mapped r b sz hr i hi))
      (fun r b sz hr i hi => (hreg r b sz hr).call_apart hrt hSr hX hσ1 hrsp1 hXq hi),
    (fun c hc => by cases hc), fresh2_none hp, (hal st2.data), (fun q hq => by rw [hbd] at hq; cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) hcv h))
      (fun h => h.elim), hP st2.data σ1 ⟨hp1.2.1, hp1.2.2.1, hp1.2.2.2.2.2, fun a h => ?_⟩ hl1 hdf2⟩
  rcases hp1.2.2.2.2.1 a h with h | h | h
  · exact hσ1.2.2.2 a h
  · exact .inr (.inl (unm_of_kept hk0 h))
  · exact .inr (.inr (hXq a h))

end

end

end ProverAsm.Bus.X64.Products.LayerVecs
