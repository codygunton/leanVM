module

public import ProverAsm.Bus.X64.Balance.Decompose.Blocks0
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Decompose.Block
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance
public meta import ProverAsm.Bus.X64.Balance.Decompose.Blocks0

/-!
# `decompose_prove`'s sides loop: from one side to the next

`side_next`: from a side's end (`cEnd s`, 5314) to the loop's head at the next side (`cD (s + 1)`), or after the last side to the loop's end (`cX`, 5321). The code adds to the two counters on the frame (`limO`), so the
facts (`PDec (s + 1)`) are kept.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

/-- **The sides loop's end** (5321): three sides done. -/
def cX : Cut2 := { cD 3 with i := 5321 }

/-- The cuts of a side's end. -/
def cutsX : List Nat := cutsK ++ [5321]

sym_walk w_cEnd0 := run code jumpTargets cutsX (cEnd 0).i (cEnd 0).S

sym_walk w_cEnd1 := run code jumpTargets cutsX (cEnd 1).i (cEnd 1).S

sym_walk w_cEnd2 := run code jumpTargets cutsX (cEnd 2).i (cEnd 2).S

/-- A side's end to the cut `B`. -/
def cXChk (s : Nat) (B : Cut2) (S : SState) : Bool := edgeOk2 [] (cEnd s) B 7 S limO && ((cEnd s).dirty ++ limO).all (covered [] [] (cEnd s) B)

theorem w_cEnd0_ok : cXChk 0 (cD 1) w_cEnd0.S0 = true := by decide +kernel

theorem w_cEnd1_ok : cXChk 1 (cD 2) w_cEnd1.S0 = true := by decide +kernel

theorem w_cEnd2_ok : cXChk 2 cX w_cEnd2.S0 = true := by decide +kernel

end

end ProverAsm.Bus.X64.Balance

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance
open ProverAsm.Bus.X64.Balance.Forms LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier
open ProverX64V3Clmul.Bus.LeafProveBalance (code jumpTargets)

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {a : BalanceArgs} {o : Origin} {m0 : MachineData}

theorem cX_edge (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3) {B : Cut2} (hBr : B.rs = c0.rs) (hBa : B.aliases = []) (hBb : B.bounds = alignD) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cEnd s) (PDec rt S σ0 m0 a o (s + 1)) g st (rtRel (widen a σ0).own)) {Sy : SState}
    (hm : Match ((cEnd s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i)) (hok : cXChk s B Sy = true) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) B (PDec rt S σ0 m0 a o (s + 1)) g st' (rtRel (widen a σ0).own) := by
  simp only [cXChk, Bool.and_eq_true] at hok
  obtain ⟨hok, hcv⟩ := hok
  have hw : writesWithin Sy limO = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  refine hA.next (σ := []) (p := 7) (lim := limO) hm hpc hok (fresh2_none (by rw [hBr]; decide))
    (fun q hq => by rw [hBa] at hq; cases hq) (fun q hq => ?_) (fun x hx => ?_)
    (psideO_leaf h hS (by omega) hA (region0 (cEnd_rs0 s) (base17 hA)) hA.p hm hw
      (fun _ _ => rfl) rfl fun _ _ _ L _ hB hag hq h3 => SideOk.keep (fun x hx => (hB.2 x hx).2.1.2.1) hag (hq h3))
  · rw [hBb] at hq
    exact alignD_ok h hS (region0 (by rw [hBr]; rfl) (base17 hA)) q hq
  · rcases hx with hx | hx
    · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcv hx)
    · exact .inr hx

/-- **From a side's end to the next side's head**, or to the loop's end. -/
theorem side_next (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cEnd s) (PDec rt S σ0 m0 a o (s + 1)) g st (rtRel (widen a σ0).own)) :
    Eventually (step1 Host.exe) (At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (if s < 2 then cD (s + 1) else cX) (PDec rt S σ0 m0 a o (s + 1)) g · (rtRel (widen a σ0).own)) st := by
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · refine At2.walk hp hA (cuts := cutsX) (jt := jumpTargets) w_cEnd0 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
    exact .done _ (cX_edge (B := cD 1) h hS hs rfl rfl rfl hA hm hpc w_cEnd0_ok)
  · refine At2.walk hp hA (cuts := cutsX) (jt := jumpTargets) w_cEnd1 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
    exact .done _ (cX_edge (B := cD 2) h hS hs rfl rfl rfl hA hm hpc w_cEnd1_ok)
  · refine At2.walk hp hA (cuts := cutsX) (jt := jumpTargets) w_cEnd2 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
    exact .done _ (cX_edge (B := cX) h hS hs rfl rfl rfl hA hm hpc w_cEnd2_ok)

#guard_axioms side_next

end

end ProverAsm.Bus.X64.Balance.Decompose
