module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Table
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Climb
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ClimbU
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Clone
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Copy
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Desc
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Front
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Hit
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.KeysSteps
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Kv
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafFit
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafHalf
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafMove
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafSplit
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafUp
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafVac
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafWrite
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Mul
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.NewRoot
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentCopy
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentEdges
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentFit
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentKey
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentLoop
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentMid
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentQuad
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentRem
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentSplit
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentHalfIn
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Root
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.RootSplit
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.RootWrite
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Search
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Start
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Update

/-!
# `Form::add_scaled`: the contract

`cut_step` takes each cut of the table (`node`, `fact`) to the end (`Done`) or a cut of smaller measure
`μT`; `add_scaled_spec` puts it after `entry_step` and closes the loop with `Cfg.spec2`. `CutStep q`: the
step from the cut at `q` for every precondition, a hypothesis for each cut whose step is not yet proved
with its measure.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

/-- Takes a step's end, `Done`, a stop entry, or cuts of smaller measure joined by `∨` and `∃`, to `Next`'s. -/
syntax "next_cut" : tactic

macro_rules
  | `(tactic| next_cut) => `(tactic| first
    | exact fun h => Or.inl h
    | exact fun h => Or.inl (Or.inr h)
    | exact fun h => to_next h.2 rfl (by decide +kernel) rfl
        (fun _ _ hp => by first | exact hp | exact ⟨_, hp⟩) h.1
    | (refine or_imp_of ?_ ?_ <;> next_cut)
    | (refine exists_imp_of fun _ => ?_; next_cut))

@[expose] public section

/-- The table's length. -/
theorem posL_length : posL.length = 109 := rfl

section
variable [Host]

/-- **The step from the cut at `q`**, for every precondition. -/
def CutStep (k : Nat) (rt : Runtime) (Sr : Nat) (q : Pos) : Prop :=
  ∀ S σ0 f g tf tg m0, AddScaledPre rt S σ0 f g tf tg m0 → addScaledStack Sr ≤ S → ∀ j, pos j = q → ∀ g' st,
    At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (node j) (fact rt S σ0 m0 f g tf tg j) g' st →
      Next k rt S σ0 f g tf tg m0 j g' st

variable {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

/-- **Each cut of the table** reaches the end or a cut of smaller measure. -/
theorem cut_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hcpy : MemcpySpec Sr) (hmm : MemmoveSpec Sr)
    (hfree : FreeSpec rt Sr) (hmul : EMulSpec Sr)
    (h_ui0 : CutStep k rt Sr (.ui 0)) (h_ui3 : CutStep k rt Sr (.ui 3)) (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hS : addScaledStack Sr ≤ S)
    (j : Nat) (g' : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (node j) (fact rt S σ0 m0 f g tf tg j) g' st) :
    Next k rt S σ0 f g tf tg m0 j g' st := by
  have hS3 : 368 ≤ S := by unfold addScaledStack at hS; omega
  unfold Next
  match j, hA with
  | 0, hA => exact (o0_step hp hpre hS hA).mono fun _ => by next_cut
  | 1, hA => exact (o1_step hp hpre hS hA).mono fun _ => by next_cut
  | 2, hA => exact (ld_step hp hpre hS hA).mono fun _ => by next_cut
  | 3, hA => exact (lx0_step hp hpre hS hA).mono fun _ => by next_cut
  | 4, hA => exact (lx1_step hp hpre hS hA).mono fun _ => by next_cut
  | 5, hA => exact (lx2_step hp hpre hS hA).mono fun _ => by next_cut
  | 6, hA => exact (lx3_step hp hpre hS hA).mono fun _ => by next_cut
  | 7, hA => exact (lx4_step hp hpre hS hA).mono fun _ => by next_cut
  | 8, hA => exact (lx5_step hp hpre hS hA).mono fun _ => by next_cut
  | 9, hA => exact (lx6_step hp hpre hS hA).mono fun _ => by next_cut
  | 10, hA => exact (lx7_step hp hpre hS hA).mono fun _ => by next_cut
  | 11, hA => exact (lt_step hp hpre hS hA).mono fun _ => by next_cut
  | 12, hA => exact (ac_step hp hpre hS hA).mono fun _ => by next_cut
  | 13, hA => exact (ed_step hp hpre hS hA).mono fun _ => by next_cut
  | 14, hA => exact (ex0_step hp hpre hS hA).mono fun _ => by next_cut
  | 15, hA => exact (ex1_step hp hpre hS hA).mono fun _ => by next_cut
  | 16, hA => exact (ex2_step hp hpre hS hA).mono fun _ => by next_cut
  | 17, hA => exact (ex3_step hp hpre hS hA).mono fun _ => by next_cut
  | 18, hA => exact (ex4_step hp hpre hS hA).mono fun _ => by next_cut
  | 19, hA => exact (ex5_step hp hpre hS hA).mono fun _ => by next_cut
  | 20, hA => exact (ex6_step hp hpre hS hA).mono fun _ => by next_cut
  | 21, hA => exact (ex7_step hp hpre hS hA).mono fun _ => by next_cut
  | 22, hA => exact (kv_step hp hmal hS hpre hA).mono fun _ => by next_cut
  | 23, hA => exact (kc1_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 24, hA => exact (kc2_step hp hcpy hS hpre hA).mono fun _ => by next_cut
  | 25, hA => exact (kc3_step hp hmal hS hpre hA).mono fun _ => by next_cut
  | 26, hA => exact (k0_step hp hmal hS hpre hA).mono fun _ => by next_cut
  | 27, hA => exact (er_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 28, hA => exact (er2_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 29, hA => exact (sn_step hp hA).mono fun _ => by next_cut
  | 30, hA => exact (sk0_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 31, hA => exact (sk1_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 32, hA => exact (sk2_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 33, hA => exact (sk3_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 34, hA => exact (sk4_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 35, hA => exact (sk5_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 36, hA => exact (sk6_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 37, hA => exact (sk7_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 38, hA => exact (sk8_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 39, hA => exact (sk9_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 40, hA => exact (sk10_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 41, hA => exact (sk11_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 42, hA => exact absurd (show PSk rt σ0 m0 f g tf tg 12 g' st.data from hA.p) no_sk12
  | 43, hA => exact (sw0_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 44, hA => exact (sw1_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 45, hA => exact (sw2_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 46, hA => exact (sw3_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 47, hA => exact (sw4_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 48, hA => exact (sw5_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 49, hA => exact (sw6_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 50, hA => exact (sw7_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 51, hA => exact (sw8_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 52, hA => exact (sw9_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 53, hA => exact (sw10_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 54, hA => exact absurd (show PSw rt σ0 m0 f g tf tg 11 g' st.data from hA.p) no_sw11
  | 55, hA => exact (sd_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 56, hA => exact (fd_step hp hfree hS hpre hA).mono fun _ => by next_cut
  | 57, hA => exact (ff_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 58, hA => exact (vac_step hp hmm hS hpre hA).mono fun _ => by next_cut
  | 59, hA => exact (lf1_step hp hmm hS hpre hA).mono fun _ => by next_cut
  | 60, hA => exact (lf2_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 61, hA => exact (lw_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 62, hA => exact (ls0_step hp hmal hS hpre hA).mono fun _ => by next_cut
  | 63, hA => exact (ls1_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 64, hA => exact (ls2_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 65, hA => exact (ls3_step hp hcpy hS hpre hA).mono fun _ => by next_cut
  | 66, hA => exact (ls4_step hp hcpy hS hpre hA).mono fun _ => by next_cut
  | 67, hA => exact (ls5_step hp hmm hS hpre hA).mono fun _ => by next_cut
  | 68, hA => exact (ls6_step hp hmm hS hpre hA).mono fun _ => by next_cut
  | 69, hA => exact (ls7_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 70, hA => exact (ls8_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 71, hA => exact (u_step hp hmal hS hpre hA).mono fun _ => by next_cut
  | 72, hA => exact (uf0_step hp hmm hS hpre hA).mono fun _ => by next_cut
  | 73, hA => exact (uf1_step hp hmm hS hpre hA).mono fun _ => by next_cut
  | 74, hA => exact (uf2_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 75, hA => exact (uf3_step hp hmm hS hpre hA).mono fun _ => by next_cut
  | 76, hA => exact (uf4_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 77, hA => exact (uf5_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 78, hA => exact (uh0_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 79, hA => exact (uh1_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 80, hA => exact (uq0_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 81, hA => exact (uq0'_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 82, hA => exact (uq1_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 83, hA => exact (uq2_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 84, hA => exact (uq4_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 85, hA => exact (us1_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 86, hA => exact (us2_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 87, hA => exact (us3_step hp hcpy hS hpre hA).mono fun _ => by next_cut
  | 88, hA => exact (us4_step hp hcpy hS hpre hA).mono fun _ => by next_cut
  | 89, hA => exact (us5_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 90, hA => exact (us6_step hp hA).mono fun _ => by next_cut
  | 91, hA => exact (us7_step hp hcpy hS hpre hA).mono fun _ => by next_cut
  | 92, hA => exact (us8_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 93, hA => exact (un0_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 94, hA => exact (unj0_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 95, hA => exact (unj1_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 96, hA => exact (unj2_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 97, hA => exact (un4_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 98, hA =>
    obtain ⟨J, hJ⟩ := hA.p
    exact (un5_step hp hpre hS3 (J := J) (at_facts hA hJ)).mono fun _ => by next_cut
  | 99, hA =>
    obtain ⟨J, hJ⟩ := hA.p
    exact (un6_step hp hmm hS hpre (J := J) (at_facts hA hJ)).mono fun _ => by next_cut
  | 100, hA => exact h_ui0 S σ0 f g tf tg m0 hpre hS 100 rfl g' st hA
  | 101, hA => exact h_ui3 S σ0 f g tf tg m0 hpre hS 101 rfl g' st hA
  | 102, hA => exact (rp0_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 103, hA => exact (rp1_step hp hmal hS hpre hA).mono fun _ => by next_cut
  | 104, hA => exact (rp2_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 105, hA => exact (rp3_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 106, hA => exact (rp4_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 107, hA => exact (v_step hp hmul hS hpre hA).mono fun _ => by next_cut
  | 108, hA => exact (v2_step hp hpre hS hA).mono fun _ => by next_cut
  | j + 109, hA => exact absurd hA.p (fact_past rt S σ0 m0 f g tf tg (by rw [posL_length]; omega) g' st.data)

/-- **`Form::add_scaled`'s contract**, with `malloc`'s, `memcpy`'s, `memmove`'s, `free`'s and `E`'s product's. -/
theorem add_scaled_spec (hp : Placed code k) (hmal : MallocSpec rt Sr) (hcpy : MemcpySpec Sr)
    (hmm : MemmoveSpec Sr) (hfree : FreeSpec rt Sr) (hmul : EMulSpec Sr)
    (h_ui0 : CutStep k rt Sr (.ui 0)) (h_ui3 : CutStep k rt Sr (.ui 3)) :
    AddScaledSpec rt Sr := by
  intro S σ0 f g tf tg hS m0 hpre
  have hl : Kraken.label! addScaledLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp hpre hS) fun st h => ?_
  rcases h with hD | ⟨g', hA⟩
  · exact .done _ hD
  · exact Cfg.spec2 node (fun _ => Hp σ0 m0) (fact rt S σ0 m0 f g tf tg) μT
      (fun j g' st hA => cut_step hp hmal hcpy hmm hfree hmul h_ui0 h_ui3 hpre hS j g' st hA) (j := 0) hA

end

end

#guard_axioms add_scaled_spec

end ProverAsm.Bus.X64.LayoutTables.AddScaled
