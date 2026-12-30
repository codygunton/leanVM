module

public import ProverX64V3Clmul.Execute.WalkMem.General
public import ProverX64V3Clmul.Execute.WalkMem.LanesForm
import ProverX64V3Clmul.Execute.WalkMem.TextCallsOf
import ProverAsm.Heavy

/-!
# `walk::<Mem>` meets its contract with the steps' `Vec` after an error (x86-64)

`WalkMemSpecLanes` from the same premises as `WalkMemSpecIn`: `walk_mem_spec_lanes` from the callees' contracts, `walkMem_of_calls_lanes` and `walkMem_of_contracts_lanes` from the C library's and
the runtime's, **`walkMem_placed_lanes`** from the placed code of the whole program; `walkMem_placed_few`: the same for reads without a long name, where each stop is a failed allocation. The loop is `head_run`'s, stated for any end that both exits reach (`head_run_to`); only what the two exits give is stronger: the error exit has the steps' `Vec`
(`err_piece_lanes`), and an `Ok` is no error.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 Kraken.X64 ProverAsm.Runtime
open ProverX64V3Clmul.Hints (HeapCalls)
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Trace (esCnt esBc cntBump)
open ProverAsm.Model.Execute (Mem Run Plan Stop RHint Op HintList runHint runOp walk walkHead hintStep maxSteps emitOf)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host]

/-- **The write-back's return is no error.** -/
theorem exitSt_lanes {k : Nat} {c : Ctx} {a : Start} {L : Nat} {st st' : MachineState} (h : ExitSt k c a L st) (hr : Ret c a st') : LanesOnErr st'.data.dmem c.res c.la := by
  obtain ⟨s, b, -, -, rel, -, -, hw, -⟩ := h
  obtain ⟨-, -, _, _, _, _, _, -, -, -, -, -, -, -, hres⟩ := hr
  rw [← rel.1, hw] at hres
  exact .of_ok hres.2.2.1

/-- **The loop to its two exits** (`head_run`), by induction on the steps left: from the head to `R`, if both exits lead there. -/
theorem head_run_to {W : Prop} {k : Nat} {c : Ctx} {a : Start} {L : Nat} {R : MachineState → Prop} {K : MemWalkKit} {rt : Runtime} {S : Nat} (hP : Pieces W K rt S k)
    (hh : ∀ t : Fin 16, HintOkIf W K rt S t) (ho : ∀ t : Fin 6, OpOkIf W K rt S t) (hpl : Placed ExecuteMem.code k)
    (hK : c.K = K) (hrt : c.rt = rt) (hS : c.S = S)
    (hx : ∀ o st, ExitSt k (c.withPc o) a L st → Eventually (step1 Host.exe) (fun st ↦ R st ∨ WStop W c a st) st)
    (he : ∀ o st, ErrSt k (c.withPc o) a L st → Eventually (step1 Host.exe) (fun st ↦ R st ∨ WStop W c a st) st) :
    ∀ f n o st, L ≤ n + f → HeadSt k (c.withPc o) a L n st →
      Eventually (step1 Host.exe) (fun st ↦ R st ∨ WStop W c a st) st := by
  intro f
  induction f with
  | zero =>
    intro n o st hf hH
    refine (hP.head (c.withPc o) a L n st hK hrt hS hH).bind fun st1 h1 ↦ ?_
    rcases h1 with h1 | h1 | h1 | ⟨s0, hn, h1 | h1⟩
    · exact hx none st1 h1
    · exact he none st1 h1
    · exact .done _ (.inr h1)
    · obtain ⟨-, -, -, -, -, -, pass, -⟩ := h1
      have := pass.lim.1; omega
    · obtain ⟨-, -, pass, -⟩ := h1
      have := pass.lim.1; omega
  | succ f ih =>
    intro n o st hf hH
    refine (hP.head (c.withPc o) a L n st hK hrt hS hH).bind fun st1 h1 ↦ ?_
    -- a pass from the dispatch on
    have hdisp : ∀ s0 : LS, s0.r.steps = n → ∀ st2,
        DispSt k (c.withPc (some s0.r.pc)) a L s0 st2 →
        Eventually (step1 Host.exe) (fun st ↦ R st ∨ WStop W c a st) st2 := by
      intro s0 hn st2 h2
      refine (hP.disp (c.withPc (some s0.r.pc)) a L s0 st2 hK hrt hS h2).bind fun st3 h3 ↦ ?_
      rcases h3 with h3 | h3
      · refine (op_step (c := c.withPc (some s0.r.pc)) ho hpl hK hrt hS h3).bind fun st4 h4 ↦ ?_
        rcases h4 with h4 | h4 | h4 | h4
        · refine (hP.back (c.withPc (some s0.r.pc)) a L s0 st4 hK hrt hS h4).bind fun st5 h5 ↦ ?_
          rcases h5 with h5 | h5
          · exact ih (s0.r.steps + 1) _ st5 (by omega) h5
          · exact .done _ (.inr h5)
        · exact ih (s0.r.steps + 1) _ st4 (by omega) h4
        · exact he (some s0.r.pc) st4 h4
        · exact .done _ (.inr h4)
      · exact .done _ (.inr h3)
    rcases h1 with h1 | h1 | h1 | ⟨s0, hn, h1 | h1⟩
    · exact hx none st1 h1
    · exact he none st1 h1
    · exact .done _ (.inr h1)
    · refine (hints_run (c := c.withPc (some s0.r.pc)) hP hh hpl hK hrt hS
        (c.plan.hintsAt s0.r.pc).length 0 st1 (by dsimp only [Ctx.withPc]; omega) h1).bind fun st2 h2 ↦ ?_
      rcases h2 with h2 | h2 | h2
      · exact hdisp s0 hn st2 h2
      · exact he (some s0.r.pc) st2 h2
      · exact .done _ (.inr h2)
    · exact hdisp s0 hn st1 h1

/-- **`walk::<Mem>`'s return with the steps' `Vec` after an error**, its code at `k`, from its callees' contracts. -/
theorem walk_mem_retSpec_lanes {K : MemWalkKit} {rt : Runtime} {S k : Nat} (hpl : Placed ExecuteMem.code k) (C : WalkMemCallees rt S) : WalkMemRetSpecLanesIf (Wide K rt S) K rt S := by
  have hP : Pieces (Wide K rt S) K rt S k := pieces_of_ends hpl C.execErrorNew C.memExtend babyBlocksPos ⟨entry_piece hpl babyBlocksPos, exit_piece hpl C.rowSetDrop, err_piece hpl C.free⟩
  intro σ plan prog x es stop bl tb hin m hpre
  rw [hpl.label ExecuteMem.entry_at, show ExecuteMem.entryOffset = 0 from rfl, Nat.add_zero]
  refine (hP.entry σ plan prog x es stop bl tb m hin hpre).bind fun st h ↦ ?_
  rcases h with h | ⟨c, L, hK, hrt, hS, hm, hplan, hprog, hstop, hH⟩
  · exact .done _ (.inr h)
  refine (head_run_to (R := fun st ↦ Ret c ⟨σ, x, es, bl, tb⟩ st ∧ LanesOnErr st.data.dmem c.res c.la) hP (fun t ↦ handlersOk C (.hint t)) (fun t ↦ handlersOk C (.op t)) hpl hK hrt hS
    (fun o st h ↦ (hP.exit (c.withPc o) _ L st hK hrt hS h).mono fun _ hr ↦ hr.imp_left fun hr ↦ ⟨hr, exitSt_lanes (c := c.withPc o) h hr⟩)
    (fun o st h ↦ err_piece_lanes hpl C.free (c.withPc o) _ L st hK hrt hS h) L x.2.1.steps c.pc st (by omega) hH).mono fun st' h' ↦ ?_
  rcases h' with ⟨⟨hpc, hrsp, hpost⟩, hl⟩ | h'
  · subst hK hrt hS hm hplan hprog hstop
    exact .inl ⟨hpc, hrsp, hpost, hl⟩
  · subst hplan hstop
    exact .inr h'

/-- **The contract from the return at the runtimes that also own bytes of the hole** (`WalkMemSpecIn.of_holed`): the clause reads no runtime. -/
theorem WalkMemSpecLanesIf.of_holed {W : Prop} {K : MemWalkKit} {rt : Runtime} {S : Nat} (h : ∀ H, (∀ p, H p → InHole p) → WalkMemRetSpecLanesIf W K (rt.holed H) S) : WalkMemSpecLanesIf W K rt S := by
  intro σ plan prog x es stop bl tb hin m P
  have hH : ∀ p, InHole p ∧ m.dmem.get? p = none → m.dmem.get? p = none := fun _ h ↦ h.2
  refine (h (fun p ↦ InHole p ∧ m.dmem.get? p = none) (fun _ h ↦ h.1) _ plan prog x es stop bl tb hin m (P.holed hH)).mono fun st hst ↦ hst.imp_left fun ⟨hpc, hsp, hr, hl⟩ ↦ ⟨hpc, hsp, ?_, hl⟩
  obtain ⟨hr, hH'⟩ := hr.unholed hH
  exact ⟨hr, fun p hp hn ↦ Option.isNone_iff_eq_none.mpr (hH' p ⟨hp, Option.isNone_iff_eq_none.mp hn⟩)⟩

/-- **`walk_mem_spec'` with the steps' `Vec` after an error.** -/
theorem walk_mem_spec_lanes {K : MemWalkKit} {rt : Runtime} {S k : Nat} (hpl : Placed ExecuteMem.code k) (C : ∀ H, (∀ p, H p → InHole p) → WalkMemCallees (rt.holed H) S) :
    WalkMemSpecLanes K rt S :=
  (WalkMemSpecLanesIf.of_holed (W := True) fun H hH ↦ (walk_mem_retSpec_lanes hpl (C H hH)).imp fun _ ↦ trivial).all

/-- **`walk_mem_spec_lanes` where the callees that make an error's text meet the narrow contracts** (`TextCalls`): for reads without a long name, each stop is a failed allocation. -/
theorem walk_mem_spec_few {K : MemWalkKit} {rt : Runtime} {S k : Nat} (hpl : Placed ExecuteMem.code k) (C : ∀ H, (∀ p, H p → InHole p) → WalkMemCallees (rt.holed H) S ∧ TextCalls (rt.holed H) S) :
    WalkMemSpecLanesIf (¬ SegWalk.NoLong K.reads) K rt S :=
  .of_holed fun H hH ↦ (walk_mem_retSpec_lanes hpl (C H hH).1).imp fun h ↦ h (C H hH).2

/-- **`walkMem_of_calls` with the steps' `Vec` after an error**, for reads without a long name: each stop is a failed allocation. -/
theorem walkMem_of_calls_few {rt : Runtime} {S0 So S : Nat} {K : MemWalkKit} (hp : WalkMemPlaced) (hpv : ∃ k, Placed ProverX64V3Clmul.Execute.KeccakPlaceValue.code k)
    (hal : (addrOf ".LCPI195_0").toNat % 32 = 0) (L : LibSpecs rt S0) (once : OnceCallSpec rt So) (hdk : DfKept) (hSo : S0 + 2960 ≤ So) (hS : So + 384 ≤ S) :
    WalkMemSpecLanesIf (¬ SegWalk.NoLong K.reads) K rt S := by
  -- As in `walkMem_of_calls`: the contract does not read the budget.
  have hc : HeapCalls (rt.withBudget S0) S0 So := ⟨rfl, L.malloc, L.calloc, L.realloc, L.free, L.memcpy, L.memmove, L.memset, hSo, once⟩
  obtain ⟨_, h⟩ := hp.walk
  obtain ⟨_, hv⟩ := hpv
  have hw : WalkMemSpecLanesIf (¬ SegWalk.NoLong K.reads) K (rt.withBudget S0) S := walk_mem_spec_few h fun H hH ↦
    ⟨walkMemCallees_of_calls hp (hc.holed hH) hdk hS (by
      have hle : ((rt.withBudget S0).holed H).budget ≤ S - 192 := show S0 ≤ S - 192 by omega
      have := PlaceValue.placeValue_of_align hal hv (hc.holed hH).ok.toOk hle
      rwa [show S - 192 + PlaceValue.fsz = S from Nat.sub_add_cancel (by omega)] at this), textCalls_of_calls hp (hc.holed hH) hS⟩
  exact fun σ plan prog x es stop bl tb hin m hm ↦ hw σ plan prog x es stop bl tb hin m { hm with }

/-- **`walkMem_of_contracts` with the steps' `Vec` after an error**, with the stops of `walkMem_of_calls_few`. -/
theorem walkMem_of_contracts_few {rt : Runtime} {S0 S : Nat} {K : MemWalkKit} {Sw off : Nat} {tb cell : BitVec 64} (hp : WalkMemPlaced)
    (hpv : ∃ k, Placed ProverX64V3Clmul.Execute.KeccakPlaceValue.code k) (hal : (addrOf ".LCPI195_0").toNat % 32 = 0)
    (hc : RuntimeContracts rt S0 Sw tb cell off) (hdk : DfKept) (hS : S0 + 3344 ≤ S) : WalkMemSpecLanesIf (¬ SegWalk.NoLong K.reads) K rt S := by
  have h := HeapCalls.of_contracts hc.withBudget rfl
  exact walkMem_of_calls_few hp hpv hal ⟨h.malloc, h.calloc, h.realloc, h.free, h.memcpy, h.memmove, h.memset⟩ h.once hdk (Nat.le_refl _) (by omega)

/-- **`walkMem_placed` with the steps' `Vec` after an error**, with the stops of `walkMem_of_calls_few`: from the placed code of the whole program. -/
theorem walkMem_placed_few {fns : List (Kraken.Label × List Directive)} {rt : Runtime} {S0 Sw off S : Nat} {tls cell : BitVec 64} {K : MemWalkKit}
    (hc : RuntimeContracts rt S0 Sw tls cell off) (hal : (addrOf ".LCPI195_0").toNat % 32 = 0) (hsub : walkMemCode ⊆ fns.map Prod.snd)
    (hp : ∀ f ∈ fns, ∃ k, Placed f.2 k) (hdk : DfKept) (hS : S0 + 3344 ≤ S) : WalkMemSpecLanesIf (¬ SegWalk.NoLong K.reads) K rt S :=
  walkMem_of_contracts_few (WalkMemPlaced.of_codes hsub hp) (placeValue_of_codes hsub hp) hal hc hdk hS

/-- **`walkMem_of_calls` with the steps' `Vec` after an error.** -/
theorem walkMem_of_calls_lanes {rt : Runtime} {S0 So S : Nat} {K : MemWalkKit} (hp : WalkMemPlaced) (hpv : ∃ k, Placed ProverX64V3Clmul.Execute.KeccakPlaceValue.code k)
    (hal : (addrOf ".LCPI195_0").toNat % 32 = 0) (L : LibSpecs rt S0) (once : OnceCallSpec rt So) (hdk : DfKept) (hSo : S0 + 2960 ≤ So) (hS : So + 384 ≤ S) :
    WalkMemSpecLanes K rt S :=
  (walkMem_of_calls_few hp hpv hal L once hdk hSo hS).all

/-- **`walkMem_of_contracts` with the steps' `Vec` after an error.** -/
theorem walkMem_of_contracts_lanes {rt : Runtime} {S0 S : Nat} {K : MemWalkKit} {Sw off : Nat} {tb cell : BitVec 64} (hp : WalkMemPlaced)
    (hpv : ∃ k, Placed ProverX64V3Clmul.Execute.KeccakPlaceValue.code k) (hal : (addrOf ".LCPI195_0").toNat % 32 = 0)
    (hc : RuntimeContracts rt S0 Sw tb cell off) (hdk : DfKept) (hS : S0 + 3344 ≤ S) : WalkMemSpecLanes K rt S :=
  (walkMem_of_contracts_few hp hpv hal hc hdk hS).all

/-- **`walkMem_placed` with the steps' `Vec` after an error**: from the placed code of the whole program. -/
theorem walkMem_placed_lanes {fns : List (Kraken.Label × List Directive)} {rt : Runtime} {S0 Sw off S : Nat} {tls cell : BitVec 64} {K : MemWalkKit}
    (hc : RuntimeContracts rt S0 Sw tls cell off) (hal : (addrOf ".LCPI195_0").toNat % 32 = 0) (hsub : walkMemCode ⊆ fns.map Prod.snd)
    (hp : ∀ f ∈ fns, ∃ k, Placed f.2 k) (hdk : DfKept) (hS : S0 + 3344 ≤ S) : WalkMemSpecLanes K rt S :=
  (walkMem_placed_few hc hal hsub hp hdk hS).all

end

end ProverX64V3Clmul.Execute.WalkMem

#guard_axioms ProverX64V3Clmul.Execute.WalkMem.WalkMemSpecLanes.plain
#guard_axioms ProverX64V3Clmul.Execute.WalkMem.walk_mem_spec_lanes
#guard_axioms ProverX64V3Clmul.Execute.WalkMem.walkMem_placed_few
#guard_axioms ProverX64V3Clmul.Execute.WalkMem.walkMem_placed_lanes
