module

public import ProverX64V3Clmul.KeccakGkr.Skip.Assembly
public import ProverX64V3Clmul.KeccakGkr.WitLayer.Spec
import ProverAsm.Heavy

/-!
# Closure1 from the runtime's contracts, and its invariant with every slot empty (x86-64)

- `closure1_placed`: Closure1's contract, from its placement and `Witness::layer`'s, on a witness
  laid out as `WitLayer.WitAt` says, and the runtime's contracts (`Contracts`): `layer_has`
  discharges the closure's `LayerHas`. `closure1_run_placed`: its run, with the bytes it writes.
- `SkipInv.congr`: with every slot empty, the job's invariant reads only the job's bytes.
- `skipHeap_empty`: with every slot empty, the job holds no block.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Model.KeccakGkr ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.KeccakGkr.WitLayer (WitV WitAt WitFp blocksOf HasBlock layer_has witFrame)

public section

theorem workerId_dtpoff : workerId ++ "@DTPOFF" = workerIdDtpoffLabel := by decide

theorem workerId_tlsld : workerId ++ "@TLSLD" = workerIdTlsIndexLabel := by decide

variable [Host] {k kl : Nat} {rt : Runtime} {S S' : Nat} {tbs : Nat → BitVec 64} {off : Nat}
  {E : SkipEnv} {M : SkipModel} {vt : BitVec 64}

/-- **Closure1's run from the runtime's contracts**, on a witness laid out as `V` that has the tasks' blocks. -/
theorem closure1_run_placed (hp : Placed SkipClmulSkipBlockClosure1.code k)
    (hl : Placed WitnessLayer.code kl) (hS : closure1Frame + S' ≤ S)
    (hC : Contracts rt S' (tbs 0) E.cell off) (h16 : 16 ≤ S')
    (htls : E.tlsIndex = addrOf workerIdTlsIndexLabel) (V : WitV) (hb : M.blocks = blocksOf V)
    (hhas : ∀ s < (M.W.rounds M.step).length, ∀ g < M.W.written, HasBlock V ((M.W.rounds M.step).getD s 0) g)
    (Keep : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop) :
    Closure1Run (SkipStop k) rt S tbs off E M vt (WitAt E.wit V) (WitFp E.wit V) Keep Ready := by
  obtain ⟨-, hcell, hmc, -, hms, -, hmal, hca, -, hpm, -, -, htg, hplt, -⟩ := hC
  refine closure1_run hp hS hmal hca hpm hms hmc htg hplt ?_ ?_ (Has := HasBlock V) ?_ hhas (witFrame E.wit V)
    (Stage.stageSpec hp) Ready
  · rw [workerId_dtpoff]; exact hcell
  · rw [workerId_tlsld]; exact htls
  · rw [hb]; exact layer_has hl h16 E.wit V

/-- **Closure1's contract from the runtime's contracts**, on a witness laid out as `V` that has the tasks' blocks: a claim stops only
where one of its allocations failed. -/
theorem closure1_placed (hp : Placed SkipClmulSkipBlockClosure1.code k)
    (hl : Placed WitnessLayer.code kl) (hS : closure1Frame + S' ≤ S)
    (hC : Contracts rt S' (tbs 0) E.cell off) (h16 : 16 ≤ S')
    (htls : E.tlsIndex = addrOf workerIdTlsIndexLabel) (V : WitV) (hb : M.blocks = blocksOf V)
    (hhas : ∀ s < (M.W.rounds M.step).length, ∀ g < M.W.written, HasBlock V ((M.W.rounds M.step).getD s 0) g)
    (Keep : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop) :
    Closure1To (SkipStop k) rt S tbs off E M vt (WitAt E.wit V) (WitFp E.wit V) Keep Ready :=
  closure1_effect (closure1_run_placed hp hl hS hC h16 htls V hb hhas Keep Ready)

end

public section

variable [Kraken.Labels] {E : SkipEnv} {M : SkipModel} {WitInv : DataMem → Prop}
  {WitFp Keep : BitVec 64 → Prop} {d d' : DataMem}

/-- **Every slot is empty** in `d`: its capacity word is the niche. -/
@[expose] def SlotsEmpty (E : SkipEnv) (M : SkipModel) (d : DataMem) : Prop :=
  ∀ i < M.T, ¬ SlotFull d E i

omit [Kraken.Labels] in
/-- With every slot empty, the job holds no block. -/
theorem skipHeap_empty (he : SlotsEmpty E M d) : skipHeap E M d = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ hb ↦ by
    obtain ⟨i, hi, hf, -⟩ := mem_skipHeap.mp hb
    exact he i hi hf

/-- The slots stay empty where the job's bytes are kept. -/
theorem SlotsEmpty.congr (he : SlotsEmpty E M d) (hN : NoWrap E.slots (128 * M.T))
    (hag : ∀ p, SkipJ E M WitFp Keep p → d'.get? p = d.get? p) : SlotsEmpty E M d' := fun i hi hf ↦
  he i hi (by
    unfold SlotFull at hf ⊢
    rwa [wordAt_eq_of_agree fun j hj ↦ hag _ (.inr (slots_of_slot hN hi
      (inRange_off (o := 8) (n := 32) (by omega) (by decide))))] at hf)

/-- **With every slot empty, the job's invariant reads only the job's bytes.** -/
theorem SkipInv.congr (h : SkipInv E M WitInv WitFp Keep d) (he : SlotsEmpty E M d)
    (hwf : WitFrame WitInv WitFp) (hag : ∀ p, SkipJ E M WitFp Keep p → d'.get? p = d.get? p) :
    SkipInv E M WitInv WitFp Keep d' := by
  have hN := h.noWrap
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hNw, hNr, hNg, hNs, -⟩ := hN
  unfold NoWrap at hNw hNr hNg
  have he' := he.congr hNs hag
  have hw : ∀ {a : BitVec 64} {n : Nat} (o : Nat) {v : Nat}, WordAt d (a + BitVec.ofNat 64 o) 8 v →
      o + 8 ≤ n → n ≤ 2 ^ 64 → (∀ p, InRange a n p → SkipRd E M WitFp Keep p) →
      WordAt d' (a + BitVec.ofNat 64 o) 8 v := fun o _ hv ho hn hR ↦
    hv.of_agree fun i hi ↦ hag _ (.inl (hR _ (inRange_off (by omega) hn)))
  have hw0 : ∀ {a : BitVec 64} {n v : Nat}, WordAt d a 8 v → 8 ≤ n → n ≤ 2 ^ 64 →
      (∀ p, InRange a n p → SkipRd E M WitFp Keep p) → WordAt d' a 8 v := fun hv ho hn hR ↦
    hv.of_agree fun i hi ↦ hag _ (.inl (hR _ (inRange_ofNat (by omega) hn)))
  have hws : ∀ {a : BitVec 64} {n : Nat} (o c : Nat) {f : ℕ → BitVec 64},
      WordsAt d (a + BitVec.ofNat 64 o) c f → o + 8 * c ≤ n → n ≤ 2 ^ 64 →
      (∀ p, InRange a n p → SkipRd E M WitFp Keep p) → WordsAt d' (a + BitVec.ofNat 64 o) c f :=
    fun o c f hv ho hn hR j hj ↦ by
      have := hv j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this ⊢
      exact hw _ this (by omega) hn hR
  have hws0 : ∀ {a : BitVec 64} {n : Nat} (c : Nat) {f : ℕ → BitVec 64}, WordsAt d a c f →
      8 * c ≤ n → n ≤ 2 ^ 64 → (∀ p, InRange a n p → SkipRd E M WitFp Keep p) → WordsAt d' a c f :=
    fun c f hv ho hn hR j hj ↦ hw _ (hv j hj) (by omega) hn hR
  refine
    { env := hws0 2 h.env (by decide) (by decide) fun _ ↦ .env
      view := hws0 3 h.view (by decide) (by decide) fun _ ↦ .view
      run := ⟨hw0 h.run.1 (by decide) (by decide) fun _ ↦ .run,
        hw 16 h.run.2 (by decide) (by decide) fun _ ↦ .run⟩
      initS := hws0 2 h.initS (by decide) (by decide) fun _ ↦ .initS
      fold := hws0 4 h.fold (by decide) (by decide) fun _ ↦ .fold
      written := hw0 h.written (by decide) (by decide) fun _ ↦ .writtenP
      nb := hw0 h.nb (by decide) (by decide) fun _ ↦ .nbP
      layer := hws 8 3 h.layer (by decide) (by decide) fun _ ↦ .layer
      groupsV := hws 8 2 h.groupsV (by decide) (by decide) fun _ ↦ .groupsV
      tls := ⟨fun i hi ↦ ?_, hw 8 h.tls.2 (by decide) (by decide) fun _ ↦ .tls⟩
      weights := fun j hj ↦ hws _ 3 (h.weights j hj) (by omega) (by omega) fun _ ↦ .weights
      rounds := hws0 _ h.rounds (Nat.le_refl _) (by omega) fun _ ↦ .rounds
      groups := fun n hn ↦ hws _ 3 (h.groups n hn) (by omega) (by omega) fun _ ↦ .groups
      wit := hwf _ _ h.wit fun p hp ↦ hag p (.inl (.wit hp))
      consts := ?_
      enough := h.enough
      writtenLe := h.writtenLe
      rowsIn := h.rowsIn
      mapped := fun p hp ↦ by rw [hag p (.inl hp)]; exact h.mapped p hp
      noWrap := h.noWrap
      slotsMapped := fun i hi ↦ ?_
      slotsApart := h.slotsApart
      slotsWf := fun i hi hf ↦ (he' i hi hf).elim
      slotsApartEach := fun i hi _ _ _ hf ↦ (he' i hi hf).elim }
  · rw [hag _ (.inl (.tls (inRange_ofNat hi (by decide))))]
    exact h.tls.1 i hi
  · obtain ⟨hl, hj, hjN⟩ := h.consts
    refine ⟨fun n hn ↦ ⟨fun i hi ↦ ?_, (hl n hn).2⟩, fun t ht j hj4 ↦ ?_, hjN⟩
    · have hNn := (hl n hn).2.1
      unfold NoWrap at hNn
      rw [hag _ (.inl (.consts (.inl ⟨n, hn, inRange_ofNat hi (by omega)⟩)))]
      exact (hl n hn).1 i hi
    · obtain ⟨v, hv, hv'⟩ := hj t ht j hj4
      exact ⟨v, hv.of_agree fun i hi ↦ hag _ (.inl (.consts (.inr ⟨t, ht,
        inRange_off (by omega) (by decide)⟩))), hv'⟩
  · unfold NoWrap at hNs
    rw [hag _ (.inr (inRange_ofNat hi (by omega)))]
    exact h.slotsMapped i hi

end

end ProverX64V3Clmul.KeccakGkr.Skip

#guard_axioms ProverX64V3Clmul.KeccakGkr.Skip.closure1_placed
