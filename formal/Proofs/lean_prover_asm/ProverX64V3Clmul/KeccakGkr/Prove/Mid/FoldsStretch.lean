module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.FoldsInl
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.FoldsCut
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1Steps
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Compose

/-!
# `Witness::prove`'s `BitFold` dispatch (`702 → 883`, x86-64)

- `folds_746_883`: the dispatch from its head, by either path, a claim's refused allocation named by its call;
- `FoldsNeed`: what the stretch needs of the host and of its callees; `folds_702_883`: the stretch `Folds883Stmt`.

`Runtime/Witness/Joint/KeccakStretch.lean` shows `FoldsNeed` for a call with two threads. **The conditions are not shown together**: it does not show `Entry` of that call.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.OpenFolds2 (foldCalls foldCalls_exits)
open ProverX64V3Clmul.BitFold (newStack)

@[expose] public section

/-- **What the dispatch of the `BitFold`s needs**: the trampoline at `kT` and `BitFold::new` at `kn`; the runtime's hole unmapped; the pool's `drain`, with
room for a claim's `BitFold::new`; the C library's contracts for a claim that runs alone. -/
structure FoldsDisp [Host] (c : Call) (kT kn : Nat) : Prop where
  tramp : Placed OpenStepSumsClosure02.code kT
  new : Placed Field.BitFoldNew.code kn
  hole : ∀ σ d, RtAt c.rt σ d → HoleUnmapped d
  drain : ∃ Sd, DrainSpecMachine c.rt Sd c.X.cell c.X.off ∧ 216 + newStack c.rt.budget ≤ Sd ∧ Sd + drainFrame + 8 ≤ c.S
  lone : ∃ tb, LoneLib c.rt tb

/-- **What the stretch `702 → 883` needs**: the dispatch's needs, `malloc` and the thread's `tls_index` lookups. -/
def FoldsNeed [Host] (c : Call) : Prop :=
  (∃ kT kn, FoldsDisp c kT kn) ∧ MallocSpec c.rt c.S ∧ TlsGetAddrSpec c.rt c.S c.X.tb ∧ PltJmp "__tls_get_addr"

end

public section

variable [Host] {k : Nat} {c : Call} {g : Nat → BitVec 64}

/-- **The `BitFold`s' dispatch** (`c746` to `c883`), by either path: a stop at a claim's refused allocation, named by its call, or the cut. -/
theorem folds_746_883 (hp : Placed WitnessProve.code k) (he : Entry c) {kT kn : Nat} (hH : FoldsDisp c kT kn) {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c746 (P746 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ ClaimNull (foldCalls kT kn) st' ∨ At2 k c.m0 2008 (Out c) NoH c883 (P883 c) g st' (rtRel (RelC c))) st := by
  obtain ⟨hpT, hpn, hho, ⟨Sd, hd, hS, hSd⟩, ⟨tb, L⟩⟩ := hH
  obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := id hA.p.p.p.run
  obtain ⟨sps, hlay⟩ := foldsLay he hA
  have hk := (foldsHeadK hA hr).kit he (foldsVt_kit he)
  refine ((ProverX64V3Clmul.DispKit.head_step kitH1 hp hk).bind fun s1 h1 ↦ h1.elim
    (fun h ↦ folds_inl hp he hA hlay hr hpT hpn L hho hS (by omega) h) fun h ↦ folds_pool hp he hA hlay hr h.T2 hSd hS hpT hpn hho hd h).mono
    fun st' h ↦ h.imp_right fun ⟨_, _, _, E⟩ ↦ E.cut he hA hr

/-- **From the groups to the `BitFold`s** (`702 → 883`). -/
theorem folds_702_883 : Folds883Stmt FoldsNeed := by
  intro k c g st hp he hH hA
  obtain ⟨⟨kT, kn, hD⟩, hmal, htls, hplt⟩ := hH
  have h731 : ∀ {g st}, At2 k c.m0 2008 (Out c) NoH c731 (P731 c) g st (rtRel (RelC c)) →
      Eventually (step1 Host.exe) (fun st' ↦ Refused k st st' ∨ ∃ g', At2 k c.m0 2008 (Out c) NoH c883 (P883 c) g' st' (rtRel (RelC c))) st := fun h ↦
    thenRun (c731_step hp he htls hplt h) fun _ ⟨_, h⟩ ↦ thenRun (c745_step he hp h) fun _ ⟨g', h⟩ ↦
      (folds_746_883 hp he hD h).mono fun _ h ↦ h.imp (fun h ↦ .inr ⟨kT, kn, hD.tramp, hD.new, h⟩) fun h ↦ ⟨g', h⟩
  refine (eventually_reaches (c702_step hp he hmal hA)).bind fun _ ⟨h, hr⟩ ↦ h.elim (fun hb ↦ ?_) fun ⟨_, h⟩ ↦ (h731 h).mono fun _ ↦ Or.imp_left (·.up hr)
  refine (eventually_reaches (back_go ret724 hb fun _ h ↦ c724_step hp he h)).bind fun _ ⟨h, hr2⟩ ↦ h.elim (fun h ↦ .done _ (.inl h)) fun ⟨_, h⟩ ↦
    (h731 h).mono fun _ ↦ Or.imp_left (·.up (hr.trans hr2))

end

#guard_axioms folds_702_883

end ProverX64V3Clmul.KeccakGkr.Prove
