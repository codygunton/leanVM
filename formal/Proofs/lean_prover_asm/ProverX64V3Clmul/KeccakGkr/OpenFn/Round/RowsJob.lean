module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.JobSite
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Dispatch
public import ProverX64V3Clmul.Runtime.Ghost.TlsSlots

/-!
# `rows_and_sums` as a job of `open`'s dispatches (x86-64)

`open` has two copies of `rows_and_sums` inlined: one on the step's inputs, one that folds the rows of a round. Each is a dispatch whose claims write their chunks' rows and add to their worker's slot.

- `rows_job`: such a dispatch is a site's job (`SiteJob`), from the claim closure's contract (`RowsRun`) and the job's invariant at the head (`RsInv`);
- `rows_done`: after the dispatch each byte of the rows is the specification's, the slots' sums add up to the specification's, and a slot's first word is `1` if it has sums and `0` if not.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- **The slots of the rows' dispatch**, from the memory `e0` at its head. -/
noncomputable abbrev rowsW (E : RsEnv) (src : RowSrc) (T n : Nat) (e0 : DataMem) : Slots := effSlots (slotV E T) (rsEff E T src.row n) e0

/-- What the dispatch writes: the rows, the slots. -/
abbrev rowsBf (E : RsEnv) (T n : Nat) (q : BitVec 64) : Prop := RowsB E n q ∨ SlotsB E T q

/-- **After the dispatch**: the rows are the specification's; slot `w`'s first word says whether it has sums, and the sums add up to the specification's. -/
structure RowsDone (E : RsEnv) (src : RowSrc) (T n : Nat) (d : DataMem) : Prop where
  rows : ∀ q, RowsB E n q → d.get? q = some (rowsVal E src.row q)
  sums : ((List.range T).map fun w ↦ sumsE (slotAcc d (slotAddr E w))).sum = (ProverAsm.Model.KeccakGkr.rowsAndSums n (rowE src.row)).2
  tag : ∀ w < T, (WordAt d (slotAddr E w) 8 1 ∧ slotAcc d (slotAddr E w) = (unredAt d (slotAddr E w + 8#64), unredAt d (slotAddr E w + 56#64))) ∨ (WordAt d (slotAddr E w) 8 0 ∧ slotAcc d (slotAddr E w) = (unredZero, unredZero))

end

public section

/-- A slot whose first word is `0` has no sums. -/
theorem slot_empty {d : DataMem} {a : BitVec 64} (h : WordAt d a 8 0) : ¬slotFull d a := by
  have h4 : WordAt d a 4 0 := wordAt_of_digits (by decide) fun i hi ↦ (h.byte (by omega)).trans (by simp)
  unfold slotFull
  rw [h4.2]; decide

theorem slot_full {d : DataMem} {a : BitVec 64} (h : WordAt d a 8 1) : slotFull d a := by
  have h4 : WordAt d a 4 1 := wordAt_of_digits (by decide) fun i hi ↦ h.byte (by omega)
  exact h4.2

theorem acc_empty {d : DataMem} {a : BitVec 64} (h : WordAt d a 8 0) : slotAcc d a = (unredZero, unredZero) := by
  unfold slotAcc slotSums
  rw [ite_eq_right (slot_empty h)]
  rfl

theorem acc_full {d : DataMem} {a : BitVec 64} (h : WordAt d a 8 1) : slotAcc d a = (unredAt d (a + 8#64), unredAt d (a + 56#64)) := by
  unfold slotAcc slotSums
  rw [ite_eq_left (slot_full h)]
  rfl

/-- A claim's write of its slot's first word. -/
theorem tag_write {d : DataMem} {a : BitVec 64} (acc : Sums) (h : WordAt d a 8 0 ∨ WordAt d a 8 1) : WordAt (writeSlot d a acc) a 8 1 := by
  classical
  refine wordAt_of_digits (by decide) fun i hi ↦ ?_
  have e1 : (a + BitVec.ofNat 64 i - a).toNat = i := by rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e2 : ¬(a + BitVec.ofNat 64 i - (a + 8#64)).toNat < 96 := by
    have : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    bv_omega
  rw [get?_writeSlot, ite_eq_right e2, e1]
  split
  · interval_cases i <;> rfl
  · rename_i hc
    have hf : slotFull d a := Classical.byContradiction fun hf ↦ hc ⟨hf, hi⟩
    exact (h.resolve_left fun h0 ↦ slot_empty h0 hf).byte hi

section
variable [Kraken.Labels] {E : RsEnv} {src : RowSrc} {lc : Label} {T n : Nat}

/-- The first word of a worker's slot after its claims. -/
theorem tag_run (G : RsGeo E src lc T n) {w : Nat} (hw : w < T) : ∀ (ks : List Claim) (d : DataMem), (∀ c ∈ ks, c.worker = w) → WordAt d (slotAddr E w) 8 0 ∨ WordAt d (slotAddr E w) 8 1 → ks ≠ [] →
    WordAt (runClaims (rsEff E T src.row n) ks d) (slotAddr E w) 8 1
  | [], _, _, _, h => absurd rfl h
  | c :: ks, d, hc, h, _ => by
    have hcw : c.worker = w := hc c List.mem_cons_self
    have h1 : WordAt (rsEff E T src.row n c d) (slotAddr E w) 8 1 := by
      unfold rsEff
      dsimp only
      rw [ite_eq_left (by omega), hcw]
      refine tag_write _ (h.imp ?_ ?_) <;> refine fun h ↦ h.of_agree fun i hi ↦ ?_ <;>
      · rw [get?_chunks G.rowsN, ite_eq_right]
        rintro ⟨t, -, ht⟩
        exact (G.rowsApart _ (ht.rows G.rowsN)).2 (slotV_slots (w := w) ⟨hw, inRange_ofNat (by omega) (by decide)⟩)
    rcases ks with _ | ⟨k, ks⟩
    · exact h1
    · exact tag_run G hw (k :: ks) _ (fun c' h' ↦ hc c' (List.mem_cons_of_mem _ h')) (.inr h1) (List.cons_ne_nil _ _)

end

section
variable [Host] {K : DispKit.DispSite} {c : OCall} {bl : List Region} {d0 : MachineData} {E : RsEnv} {src : RowSrc} {lc : Label} {n S : Nat} {vt : BitVec 64} {entry : Int64}

/-- **The dispatch of the rows as a job**, its claim closure at `entry`. -/
theorem rows_job (hrun : RowsRun c.rt S c.X.T c.X.tbs entry lc E src n vt c.X.cell fun _ ↦ False) (hs : src.Local) (hinv : RsInv E src lc c.X.T n d0.dmem) (h0 : 0 < E.rowsP.toNat) (hn : 0 < n)
    (hjob : K.job c.dc (tasks n) = rsJob E n vt entry) (hrd : ∀ x, RsRd E src lc x → SiteG K c bl x) (hrw : (E.rowsP, 96 * n) ∈ bl) (hsl : (E.slots, 128 * c.X.T) ∈ bl) :
    SiteJob K c bl d0 (tasks n) S (rowsW E src c.X.T n d0.dmem) (RsJ E src lc c.X.T n) (RsRd E src lc) (rowsBf E c.X.T n) (ownW (slotV E c.X.T) (rowsOf E n))
      (OwnAs (rowsOf E n) (rsEff E c.X.T src.row n) d0.dmem) [] := by
  have G := hinv.geo h0
  have F := rs_folds hs G
  have hN := G.rowsN
  have src' : ∀ x, RsJ E src lc c.X.T n x → SiteG K c bl x := fun x hx ↦ hx.elim (hrd x) fun hx ↦ .inr (.inl (.inr (hx.elim (fun h ↦ ⟨_, hrw, h⟩) fun h ↦ ⟨_, hsl, h⟩)))
  have hag : ∀ {e : DataMem}, (∀ x, SiteG K c bl x → e.get? x = d0.dmem.get? x) → ∀ q, RsJ E src lc c.X.T n q → e.get? q = d0.dmem.get? q := fun he q hq ↦ he q (src' q hq)
  have hrows : ∀ {cl : Claim} {q : BitVec 64}, rowsOf E n cl q → RowsB E n q := fun ⟨t, _, _, h⟩ ↦ h.rows hN
  exact
    { lt := by unfold tasks rowChunk; omega
      pos := by unfold tasks rowChunk; omega
      use := fun e he ↦ F.use (hag he)
      post := fun cl d d' _ hQ hk q hq ↦ (hk q (.inr hq)).trans (hQ q hq)
      run := ⟨fun _ ↦ 1, fun e he ↦ by
        rw [hjob]
        exact ClaimRunTls.slots hrun F hinv (hag he) fun cl q _ h ↦ h.imp id fun h ↦ .inl (hrows h)⟩
      reads := fun x hx ↦ .inl hx
      src := src'
      line := fun w hw x hx ↦ .inr (slotV_slots hx)
      wr := fun cl x _ hx ↦ hx.symm.imp hrows slotV_slots
      out := fun x hx ↦ ⟨.inr hx, .inr (hx.elim (fun h ↦ ⟨_, hrw, h⟩) fun h ↦ ⟨_, hsl, h⟩)⟩
      calls := fun _ h ↦ absurd h List.not_mem_nil }

/-- **What the dispatch leaves**, the slots empty at its head. -/
theorem rows_done {k : Nat} {σc σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {cs : List Claim} {st : MachineState} {Bf : BitVec 64 → Prop} (hinv : RsInv E src lc c.X.T n d0.dmem) (h0 : 0 < E.rowsP.toNat)
    (hz : ∀ w < c.X.T, WordAt d0.dmem (slotAddr E w) 8 0)
    (D : JobEnd K k c (rowsW E src c.X.T n d0.dmem) Bf (OwnAs (rowsOf E n) (rsEff E c.X.T src.row n) d0.dmem) (tasks n) σc lines d0 σ' lines' cs st) : RowsDone E src c.X.T n st.data.dmem := by
  have G := hinv.geo h0
  have hti := D.slots.tiles
  have hslot : ∀ w < c.X.T, ∀ q, InRange (slotAddr E w) 104 q → st.data.dmem.get? q = (runClaims (rsEff E c.X.T src.row n) (cs.filter (·.worker == w)) d0.dmem).get? q := fun w hw q hq ↦ D.slots.after w hw q ⟨hw, hq⟩
  have hfw : ∀ w, ∀ cl ∈ cs.filter (·.worker == w), cl.worker = w := fun w cl hc ↦ by simpa using (List.mem_filter.1 hc).2
  refine ⟨fun q hq ↦ ?_, slots_total src.row n hti fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨cs', hti', hQ⟩ := D.post
    have hch := InChunk.of_rows G.rowsN hq
    set t := (q - E.rowsP).toNat / (96 * rowChunk)
    have ht : t < tasks n := by
      have := (inChunk_iff G.rowsN).1 hch
      unfold chunkLen at this
      unfold tasks
      unfold rowChunk at *
      omega
    have hmem : t ∈ cs'.flatMap claimTasks := by rw [hti'.flatMap_tasks]; exact List.mem_range'_1.2 ⟨Nat.zero_le _, by omega⟩
    obtain ⟨cl, hc, htc⟩ := List.mem_flatMap.1 hmem
    have hP : rowsOf E n cl q := rowsOf_iff.2 ⟨t, htc, hch⟩
    exact (hQ cl hc q hP).trans (rsEff_rows G hP)
  · rw [slotAcc_congr (hslot w hw), slotAcc_run hw _ _ (hfw w), acc_empty (hz w hw)]
  · have keep : ∀ {v : Nat}, WordAt (runClaims (rsEff E c.X.T src.row n) (cs.filter (·.worker == w)) d0.dmem) (slotAddr E w) 8 v → WordAt st.data.dmem (slotAddr E w) 8 v := fun h ↦
      h.of_agree fun i hi ↦ hslot w hw _ (inRange_ofNat (by omega) (by decide))
    rcases hf : cs.filter (·.worker == w) with _ | ⟨cl, ks⟩
    · rw [hf] at keep
      have := keep (v := 0) (hz w hw)
      exact .inr ⟨this, acc_empty this⟩
    · have := keep (tag_run G hw _ _ (hfw w) (.inl (hz w hw)) (by rw [hf]; exact List.cons_ne_nil _ _))
      exact .inl ⟨this, acc_full this⟩

end

end

#guard_axioms rows_job
#guard_axioms rows_done

end ProverX64V3Clmul.KeccakGkr.OpenFn
