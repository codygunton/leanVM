module

public import ProverX64V3Clmul.Runtime.OnEach
public import ProverAsm.Layout.X64.Build.S4.FillsThenEnd
import ProverAsm.Layout.X64.Build.Back.Tables
import ProverAsm.Heavy

/-!
# The build's six fills in their order, on one path (x86-64)

The fills alone, without what comes after the last one:

- `FillsOn L Call Done Stp k t C`: `FillsTo` with nothing at its end; `FillsTo.fills`;
- **`warm_order2009`**: the six fills from 2009 with a pool; **`ColdIn.order2009`**: from 2009 with no pool, for every count of threads.
-/

namespace ProverAsm.Layout.X64.Build.S4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Layout.TableFill (Call ColdFill ColdPost FillPost)
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Disp
    ProverAsm.Layout.X64.Build.Back
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverX64V3Clmul.DispKit (Runs Can CanIn ChainKind)
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM
open scoped List

set_option Elab.async false

@[expose] public section

/-- **The fills of `k` tables from table `t` on, in their order on the path `L` after the states `C`**: the call `c` of a table's fill (`Call`), its return `r` (`Done`), then the next table's.
Or a stop (`Stp`) in the place of a call or of a return; then nothing is said of the fills after it. -/
def FillsOn (L : List MachineState) (Call : Nat → MachineState → Prop) (Done : Nat → MachineState → MachineState → Prop) (Stp : MachineState → Prop) :
    Nat → Nat → List MachineState → Prop
  | 0, _, _ => True
  | k + 1, t, C => ∃ c, C ++ [c] <+ L ∧ (Stp c ∨ Call t c ∧ ∃ r, C ++ [c] ++ [r] <+ L ∧ (Stp r ∨ Done t c r ∧ FillsOn L Call Done Stp k (t + 1) (C ++ [c] ++ [r])))

end

public section

section
variable {L : List MachineState} {Call Call' : Nat → MachineState → Prop} {Done Done' : Nat → MachineState → MachineState → Prop} {Stp Stp' : MachineState → Prop} {P : List MachineState → Prop}

/-- After fewer states. -/
theorem FillsOn.anti : ∀ {k t : Nat} {C D : List MachineState}, D <+ C → FillsOn L Call Done Stp k t C → FillsOn L Call Done Stp k t D
  | 0, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, hd, ⟨c, h1, h2⟩ => ⟨c, (hd.append (.refl _)).trans h1, h2.imp_right fun ⟨h3, r, h4, h5⟩ ↦
      ⟨h3, r, ((hd.append (.refl _)).append (.refl _)).trans h4, h5.imp_right fun ⟨h6, h7⟩ ↦ ⟨h6, h7.anti ((hd.append (.refl _)).append (.refl _))⟩⟩⟩

/-- `FillsOn` with weaker facts at its calls, returns and stops. -/
theorem FillsOn.map (h1 : ∀ t c, Call t c → Call' t c) (h2 : ∀ t c r, Done t c r → Done' t c r) (h3 : ∀ s, Stp s → Stp' s) :
    ∀ {k t : Nat} {C : List MachineState}, FillsOn L Call Done Stp k t C → FillsOn L Call' Done' Stp' k t C
  | 0, _, _, _ => trivial
  | _ + 1, _, _, ⟨c, k1, k2⟩ => ⟨c, k1, k2.imp (h3 c) fun ⟨k3, r, k4, k5⟩ ↦ ⟨h1 _ c k3, r, k4, k5.imp (h3 r) fun ⟨k6, k7⟩ ↦ ⟨h2 _ c r k6, k7.map h1 h2 h3⟩⟩⟩

/-- The fills alone. -/
theorem FillsTo.fills : ∀ {k t : Nat} {C : List MachineState}, FillsTo L Call Done Stp P k t C → FillsOn L Call Done Stp k t C
  | 0, _, _, _ => trivial
  | _ + 1, _, _, ⟨c, h1, h2⟩ => ⟨c, h1, h2.imp_right fun ⟨h3, r, h4, h5⟩ ↦ ⟨h3, r, h4, h5.imp_right fun ⟨h6, h7⟩ ↦ ⟨h6, FillsTo.fills h7⟩⟩⟩

end

section
variable [Host] {Stp : MachineState → Prop} {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S Sr Sp Sf : Nat} {σ0 : RtState} {T : Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {cd : Nat} {m0 : MachineData} {b s0 : MachineState}

/-- **The six fills in their order from 2009 with a pool.** -/
theorem warm_order2009_in {μ : ChainKind} {st : MachineState} (hp : Placed code cd) (h : BuildPreAt none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hst : StopOk Stp a) (hSr : Sr + 8 ≤ S) (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sr) (hnc : NCommittedSpec)
    (hSp : Sp + 8 ≤ S) (hpad : PaddingKeptSpec rt Sp) (hτ : TausFit a.layout) {off : Nat} (ho : sc.off = off)
    (hfs : TableFill.FillsSpecOn rt Sf cell tb off Stp) (hP : PoolPlaced σ0 T pool wp cell sc m0.dmem) (htb : sc.tbs 0 = tb)
    (hL : a.LanesHeld) (hmem : 0 < a.mem.len) (hx : At2009 none Stp Q rt S σ0 T pool wp cell sc a cd tb m0 st) {C : List MachineState} (hr0 : Runs Host.exe s0 st) :
    CanIn μ b C st (fun L ↦ FillsOn L (fun t c ↦ WarmCall Stp rt Sf cell tb off (cd + 2113) a t c ∧ Runs Host.exe s0 c) (WarmDone rt Sf cell tb off (cd + 2113) a)
      (fun s ↦ Stp s ∧ Runs Host.exe s0 s) 6 0 C) := by
  exact (warm_order_to2009_in (P := fun _ _ ↦ True) hp h hst hSr hSf hfree hnc hSp hpad hτ ho hfs hP htb hL hmem hx (fun _ {_ _} _ h ↦ h) (fun _ _ _ _ ↦ .pure fun _ _ ↦ trivial) hr0).mono
    fun L hL h ↦ h.elim (fun hx ↦ ⟨st, hL, .inl ⟨hx, hr0⟩⟩) fun h ↦ h.fills.anti (List.sublist_append_left _ _)

/-- `warm_order2009_in` for some path (`Can`). -/
theorem warm_order2009 {st : MachineState} (hp : Placed code cd) (h : BuildPreAt none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hst : StopOk Stp a) (hSr : Sr + 8 ≤ S) (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sr) (hnc : NCommittedSpec)
    (hSp : Sp + 8 ≤ S) (hpad : PaddingKeptSpec rt Sp) (hτ : TausFit a.layout) {off : Nat} (ho : sc.off = off)
    (hfs : TableFill.FillsSpecOn rt Sf cell tb off Stp) (hP : PoolPlaced σ0 T pool wp cell sc m0.dmem) (htb : sc.tbs 0 = tb)
    (hL : a.LanesHeld) (hmem : 0 < a.mem.len) (hx : At2009 none Stp Q rt S σ0 T pool wp cell sc a cd tb m0 st) {C : List MachineState} (hr0 : Runs Host.exe s0 st) :
    Can b C st (fun L ↦ FillsOn L (fun t c ↦ WarmCall Stp rt Sf cell tb off (cd + 2113) a t c ∧ Runs Host.exe s0 c) (WarmDone rt Sf cell tb off (cd + 2113) a)
      (fun s ↦ Stp s ∧ Runs Host.exe s0 s) 6 0 C) :=
  warm_order2009_in (μ := .path) hp h hst hSr hSf hfree hnc hSp hpad hτ ho hfs hP htb hL hmem hx hr0

end

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt : Runtime} {S Sr Sp Sf Si off n cd : Nat} {σ0 : RtState} {tb : BitVec 64}
  {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {pool wp0 : BitVec 64} {line0 : BitVec 64 × Nat} {m0 : MachineData}
  {Stp : MachineState → Prop} {b s0 : MachineState} (hp : Placed code cd)
  (C : ColdIn rt S σ0 tb off prog img steps a n pool wp0 line0 m0) (hst : StopOk Stp (onFoot a m0)) (hSf : Sf + 8 ≤ S)
  (hτ : TausFit a.layout) (hSr : Sr + 8 ≤ S) (hfree : FreeSpec rt Sr) (hnc : NCommittedSpec) (hSp : Sp + 8 ≤ S)
  (hpad : PaddingKeptSpec rt Sp) (hmem : 0 < a.mem.len)
  (hcf : TableFill.ColdFillsSpecS rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off (Disp.PlAt tb off) Stp)
  (hfs : TableFill.FillsSpecS rt Sf (tb + addrOf workerIdDtpoffLabel) tb off)
include hp C hst hSf hτ hSr hfree hnc hSp hpad hmem hcf hfs

/-- **The six fills in their order from 2009 with no pool.** -/
theorem ColdIn.order2009_in {μ : ChainKind} {st : MachineState} (hL : a.LanesHeld)
    (hx : At2009 (some n) Stp Q rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line0) (onFoot a m0) cd tb m0 st) {D : List MachineState}
    (hr0 : Runs Host.exe s0 st) :
    CanIn μ b D st (fun L ↦ FillsOn L (fun t c ↦ (ColdCall Stp rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t n c ∨
        WarmCall Stp rt Sf (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t c) ∧ Runs Host.exe s0 c)
      (fun t c r ↦ ColdDone rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t n c r ∨ WarmDone rt Sf (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t c r)
      (fun s ↦ Stp s ∧ Runs Host.exe s0 s) 6 0 D) := by
  have h := C.start.buildPre
  have hS8 := C.start.eight
  rcases start_at h hL hS8 hmem hx with hx | ⟨g, hA⟩
  · exact .pure fun L hL ↦ ⟨st, hL, .inl ⟨hx, hr0⟩⟩
  refine .next (start_step hp h hSr hfree hA) fun s ⟨g, hA⟩ _ r1 ↦ .next (f1_step hp h hL hSr hfree hA) fun s ⟨g, hA⟩ _ r2 ↦ .next (f2_step hp h hS8 hA) fun s ⟨g, hA⟩ _ r3 ↦ ?_
  exact (C.order_to_in (P := fun _ _ ↦ True) hp hst hSf hτ hSr hfree hnc hSp hpad hmem hcf hfs (.inr fun _ _ ↦ trivial) (fun _ {_ _} _ h ↦ h) (fun _ _ _ _ ↦ .pure fun _ _ ↦ trivial) 6 0 _ s rfl
    (fun _ ↦ ⟨g, hA⟩) (.inl (by decide)) (((hr0.trans r1).trans r2).trans r3)).mono fun L _ h ↦
    FillsOn.anti ((((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)) h.fills

/-- `order2009_in` for some path (`Can`). -/
theorem ColdIn.order2009 {st : MachineState} (hL : a.LanesHeld)
    (hx : At2009 (some n) Stp Q rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line0) (onFoot a m0) cd tb m0 st) {D : List MachineState}
    (hr0 : Runs Host.exe s0 st) :
    Can b D st (fun L ↦ FillsOn L (fun t c ↦ (ColdCall Stp rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t n c ∨
        WarmCall Stp rt Sf (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t c) ∧ Runs Host.exe s0 c)
      (fun t c r ↦ ColdDone rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t n c r ∨ WarmDone rt Sf (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t c r)
      (fun s ↦ Stp s ∧ Runs Host.exe s0 s) 6 0 D) :=
  ColdIn.order2009_in (μ := .path) hp C hst hSf hτ hSr hfree hnc hSp hpad hmem hcf hfs hL hx hr0

end

end

#guard_axioms warm_order2009
#guard_axioms warm_order2009_in
#guard_axioms ColdIn.order2009
#guard_axioms ColdIn.order2009_in

end ProverAsm.Layout.X64.Build.S4
