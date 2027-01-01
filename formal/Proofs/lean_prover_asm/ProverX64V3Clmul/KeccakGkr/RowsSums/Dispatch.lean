module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Job
public import ProverAsm.Runtime.Sites.Commit.Merkle

/-!
# The dispatch of `rows_and_sums`' job

- `slotAcc_writeSlot`: a slot written holds what was written;
- `chunkE`: a chunk's sums, as elements; the claims' folds add them (`foldl_chunkStep_add`), so the slots add up to the model's sums, whichever worker
  ran which chunk (`slots_total`);
- `SiteBytes`: what a dispatch site shows of the job's bytes; `rows_dispatch`: from a site's `DispatchAt`, the pool's one contract and a claim
  closure's confined walk (`RowsRun`), on empty slots: every row is the row closure's, and the slots' sums, as elements, add up to the model's.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums

open NativeRustcX64 ProverAsm.Runtime ProverAsm.FieldE LeanVM.Parameters

@[expose] public section

/-- Chunk `t`'s sums, as elements. -/
noncomputable def chunkE (row : ℕ → Row) (n t : ℕ) : E × E := rowsChunk (rowE row) n (0, 0) t

/-- **What a dispatch site shows of the job's bytes**: off the pool, the runtime and `drain`'s stack; the slots and the rows are no slot of the site. -/
structure SiteBytes [Kraken.Labels] (E : RsEnv) (src : RowSrc) (lc : Label) (T n : Nat) (D : ProverAsm.Runtime.Disp) : Prop where
  off : ∀ q, RsJ E src lc T n q → ¬ scratch D.m (D.S + drainFrame) q ∧ ¬ D.Id q ∧ ¬ D.Barred q ∧ OffRt D.σ D.T D.tbs D.off D.lines q
  fixed : ∀ q, RowsB E n q ∨ SlotsB E T q → ¬ D.Fixed q

end

public section

/-! ## A slot written -/

theorem wordOf_bytes {d : DataMem} {a : BitVec 64} {m v : Nat} (hv : v < 256 ^ m)
    (h : ∀ i < m, d.get? (a + BitVec.ofNat 64 i) = some (UInt8.ofNat (v / 256 ^ i))) : wordOf d a m = v := (wordAt_of_digits hv h).2

theorem unredAt_bytes {d : DataMem} {a : BitVec 64} {u : F192Unreduced} (h : ∀ i < 48, d.get? (a + BitVec.ofNat 64 i) = some (unredByte u i)) :
    unredAt d a = u := by
  have h2 : ∀ (o : Nat) (w : BitVec 128), o + 16 ≤ 48 → (∀ i < 16, unredByte u (o + i) = UInt8.ofNat (w.toNat / 256 ^ i)) →
      BitVec.ofNat 128 (wordOf d (a + BitVec.ofNat 64 o) 16) = w := fun o w ho hw ↦ by
    rw [wordOf_bytes (v := w.toNat) (by have := w.isLt; norm_num at this ⊢; exact this) fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, h _ (by omega), hw i hi], BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e0 := h2 0 u.d0 (by decide) fun i hi ↦ by
    unfold unredByte
    rw [ite_eq_left (by omega), show (0 + i) % 16 = i by omega]
  have e1 := h2 16 u.d1 (by decide) fun i hi ↦ by
    unfold unredByte
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show (16 + i) % 16 = i by omega]
  have e2 := h2 32 u.d2 (by decide) fun i hi ↦ by
    unfold unredByte
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show (32 + i) % 16 = i by omega]
  rw [show a + BitVec.ofNat 64 0 = a by simp] at e0
  unfold unredAt
  rw [e0, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, e1, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, e2]

theorem slotFull_writeSlot (d : DataMem) (a : BitVec 64) (acc : Sums) : slotFull (writeSlot d a acc) a := by
  classical
  unfold slotFull
  by_cases h : slotFull d a
  · rw [← show wordOf d a 4 = 1 from h]
    refine wordOf_congr fun i hi ↦ ?_
    rw [get?_writeSlot, ite_eq_right (by bv_omega), ite_eq_right (by simp [h])]
  · refine wordOf_bytes (by decide) fun i hi ↦ ?_
    rw [get?_writeSlot, ite_eq_right (by bv_omega), show (a + BitVec.ofNat 64 i - a).toNat = i by bv_omega, ite_eq_left ⟨h, by omega⟩]
    interval_cases i <;> rfl

theorem slotAcc_writeSlot (d : DataMem) (a : BitVec 64) (acc : Sums) : slotAcc (writeSlot d a acc) a = acc := by
  classical
  have hs : ∀ i < 96, (writeSlot d a acc).get? (a + 8#64 + BitVec.ofNat 64 i) = some (sumsByte acc i) := fun i hi ↦ by
    have e : (a + 8#64 + BitVec.ofNat 64 i - (a + 8#64)).toNat = i := by bv_omega
    rw [get?_writeSlot, e, ite_eq_left hi]
  have hf := slotFull_writeSlot d a acc
  have e1 : unredAt (writeSlot d a acc) (a + 8#64) = acc.1 := unredAt_bytes fun i hi ↦ by
    rw [hs i (by omega), sumsByte, ite_eq_left hi]
  have e2 : unredAt (writeSlot d a acc) (a + 56#64) = acc.2 := unredAt_bytes fun i hi ↦ by
    have := hs (48 + i) (by omega)
    rw [show a + 8#64 + BitVec.ofNat 64 (48 + i) = a + 56#64 + BitVec.ofNat 64 i by bv_omega] at this
    rw [this, sumsByte, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  unfold slotAcc slotSums
  rw [ite_eq_left hf, e1, e2]
  rfl

/-! ## The sums add up -/

theorem rowsChunk_add (row : ℕ → Vector E 4) (n : ℕ) (acc : E × E) (t : ℕ) : rowsChunk row n acc t = acc + rowsChunk row n (0, 0) t := by
  unfold rowsChunk
  dsimp only
  generalize List.range (min 1024 (n - t * 1024) / 2) = l
  have key : ∀ (l : List ℕ) (f : ℕ → E × E) (a : E × E), l.foldl (fun acc p ↦ (acc.1 + (f p).1, acc.2 + (f p).2)) a =
      a + l.foldl (fun acc p ↦ (acc.1 + (f p).1, acc.2 + (f p).2)) (0, 0) := by
    intro l f
    induction l with
    | nil => intro a; simp
    | cons p l ih =>
      intro a
      rw [List.foldl_cons, List.foldl_cons, ih, ih (_ + _, _ + _)]
      ext <;> simp [add_assoc]
  exact key l (fun p ↦ (_, _)) acc

theorem foldl_chunkStep_add (row : ℕ → Row) (n : ℕ) (ts : List ℕ) (acc : Sums) :
    sumsE (ts.foldl (chunkStep row n) acc) = sumsE acc + (ts.map (chunkE row n)).sum := by
  rw [foldl_chunkStep_sumsE]
  generalize sumsE acc = a
  induction ts generalizing a with
  | nil => simp
  | cons t ts ih => rw [List.foldl_cons, ih, rowsChunk_add, List.map_cons, List.sum_cons, add_assoc]; rfl

/-- **The slots add up to the model's sums**: worker `w`'s slot holds, from zero, the chunks of its claims. -/
theorem slots_total (row : ℕ → Row) (n : ℕ) {T : ℕ} {cs : List Claim} (ht : Tiles T 0 (tasks n) cs) {v : ℕ → Sums}
    (hv : ∀ w < T, v w = ((cs.filter (·.worker == w)).flatMap chunksOf).foldl (chunkStep row n) (unredZero, unredZero)) :
    ((List.range T).map fun w ↦ sumsE (v w)).sum = (ProverAsm.Model.KeccakGkr.rowsAndSums n (rowE row)).2 := by
  have h1 : (List.range T).map (fun w ↦ sumsE (v w)) =
      (List.range T).map fun w ↦ ((cs.filter (·.worker == w)).map fun c ↦ ((chunksOf c).map (chunkE row n)).sum).sum := by
    refine List.map_congr_left fun w hw ↦ ?_
    rw [hv w (List.mem_range.1 hw), foldl_chunkStep_add, sumsE_zero, show ((0, 0) : E × E) = 0 from rfl, zero_add]
    generalize cs.filter (·.worker == w) = l
    induction l with
    | nil => rfl
    | cons c l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
  have h2 : ∀ (l : List Claim), (∀ c ∈ l, c.worker < T) → ∀ f : Claim → E × E,
      ((List.range T).map fun w ↦ ((l.filter (·.worker == w)).map f).sum).sum = (l.map f).sum := by
    intro l hl f
    induction l with
    | nil => simp
    | cons c l ih =>
      have hc := hl c List.mem_cons_self
      rw [List.map_cons, List.sum_cons, ← ih fun c hc ↦ hl c (List.mem_cons_of_mem _ hc)]
      have e : ∀ w, (((c :: l).filter (·.worker == w)).map f).sum = (if w = c.worker then f c else 0) + ((l.filter (·.worker == w)).map f).sum := by
        intro w
        by_cases h : c.worker = w
        · rw [List.filter_cons_of_pos (by simp [h]), ite_eq_left h.symm, List.map_cons, List.sum_cons]
        · rw [List.filter_cons_of_neg (by simp [h]), ite_eq_right (Ne.symm h), zero_add]
      simp only [e, List.sum_map_add]
      have h6 : ∀ m, ((List.range m).map fun w ↦ if w = c.worker then f c else 0).sum = if c.worker < m then f c else 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton, List.sum_singleton]
          rcases Nat.lt_trichotomy c.worker m with h | h | h
          · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left (by omega), add_zero]
          · rw [ite_eq_right (by omega), ite_eq_left h.symm, ite_eq_left (by omega), zero_add]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
      rw [h6, ite_eq_left hc]
  rw [h1, h2 cs (fun c hc ↦ (ht.claimOf c hc).2.2), rowsAndSums_sums]
  have h3 : (cs.map fun c ↦ ((chunksOf c).map (chunkE row n)).sum).sum = ((List.range (tasks n)).map (chunkE row n)).sum := by
    have h4 := ht.flatMap_tasks
    rw [Nat.sub_zero, ← List.range_eq_range'] at h4
    rw [← h4]
    clear h4 h1 hv ht h2
    induction cs with
    | nil => rfl
    | cons c l ih => rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, List.map_append, List.sum_append]; rfl
  rw [h3]
  have h5 : ∀ (ts : List ℕ) (a : E × E), ts.foldl (rowsChunk (rowE row) n) a = a + (ts.map (chunkE row n)).sum := by
    intro ts
    induction ts with
    | nil => simp
    | cons t ts ih => intro a; rw [List.foldl_cons, ih, rowsChunk_add, List.map_cons, List.sum_cons, add_assoc]; rfl
  rw [h5, show ((0, 0) : E × E) = 0 from rfl, zero_add]

/-- **A worker's slot after its claims**: every chunk of them folded in, in their order. -/
theorem slotAcc_run {E : RsEnv} {T n : Nat} {row : ℕ → Row} {w : Nat}
    (hw : w < T) : ∀ (ks : List Claim) (d : DataMem), (∀ c ∈ ks, c.worker = w) →
      slotAcc (runClaims (rsEff E T row n) ks d) (slotAddr E w) = (ks.flatMap chunksOf).foldl (chunkStep row n) (slotAcc d (slotAddr E w))
  | [], _, _ => rfl
  | c :: ks, d, h => by
    have hc : c.worker = w := h c List.mem_cons_self
    rw [runClaims, slotAcc_run hw ks _ fun c hc ↦ h c (List.mem_cons_of_mem _ hc), List.flatMap_cons, List.foldl_append]
    congr 1
    unfold rsEff
    dsimp only
    rw [ite_eq_left (by omega), hc, slotAcc_writeSlot]

theorem slotFull_run {E : RsEnv} {T n : Nat} {row : ℕ → Row} {w : Nat} (hw : w < T) : ∀ (ks : List Claim) (d : DataMem),
    (∀ c ∈ ks, c.worker = w) → ks ≠ [] → slotFull (runClaims (rsEff E T row n) ks d) (slotAddr E w)
  | [], _, _, h => absurd rfl h
  | [c], d, h, _ => by
    have hc : c.worker = w := h c List.mem_cons_self
    show slotFull (rsEff E T row n c d) _
    unfold rsEff
    dsimp only
    rw [ite_eq_left (by omega), hc]
    exact slotFull_writeSlot _ _ _
  | c :: k :: ks, d, h, _ => slotFull_run hw (k :: ks) _ (fun c hc ↦ h c (List.mem_cons_of_mem _ hc)) (List.cons_ne_nil _ _)

/-- A claim's own rows' bytes after it. -/
theorem rsEff_rows [Kraken.Labels] {E : RsEnv} {src : RowSrc} {lc : Label} {T n : Nat} (G : RsGeo E src lc T n) {c : Claim} {d : DataMem}
    {p : BitVec 64} (hp : rowsOf E n c p) : (rsEff E T src.row n c d).get? p = some (rowsVal E src.row p) := by
  classical
  have h1 : ((chunksOf c).foldl (writeChunk E src.row n) d).get? p = some (rowsVal E src.row p) := by
    rw [get?_chunks G.rowsN, ite_eq_left (rowsOf_iff.1 hp)]
  unfold rsEff
  dsimp only
  split
  · rename_i hw
    obtain ⟨t, -, -, h⟩ := hp
    rw [writeSlot_off fun h' ↦ (G.rowsApart p (h.rows G.rowsN)).2 (slotV_slots ⟨hw, h'⟩), h1]
  · exact h1

/-! ## The dispatch -/

variable [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {cell : BitVec 64} {σ : RtState} {lines : Nat → BitVec 64 × Nat}
  {wp : BitVec 64} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I : MachineState → Prop}
  {E : RsEnv} {src : RowSrc} {lc : Label} {n : Nat} {vt : BitVec 64} {entry : Int64}

omit [Host] in
theorem SiteBytes.jobOk [Kraken.Labels] {D : ProverAsm.Runtime.Disp} (h : SiteBytes E src lc T n D)
    (hm : ∀ q, RsJ E src lc T n q → (D.m.dmem.get? q).isSome) (hn : 96 * n < 2 ^ 64) :
    JobOk D (RsJ E src lc T n) (fun _ ↦ RsRd E src lc) (ownW (slotV E T) (rowsOf E n)) where
  mapped := hm
  off := h.off
  reads _ q _ hq := .inl (.inl hq)
  writes c q _ hq := by
    rcases hq with hq | ⟨t, -, -, hq⟩
    · exact ⟨.inr (.inr (slotV_slots hq)), h.fixed q (.inr (slotV_slots hq))⟩
    · exact ⟨.inr (.inl (hq.rows hn)), h.fixed q (.inl (hq.rows hn))⟩

/-- **The dispatch of the rows and their sums, from its opening**, for any set of stops `Stp` of the site: it stops there, or the site is at `out`
in a state of its own invariant, the wait over, memory as `DrainEnd` says; every row is the row closure's; and the slots' sums, as elements, add up
to the model's. A slot that no claim filled is as before. -/
theorem rows_dispatch {Stp : MachineState → Prop} (hd : DrainSpecMachine rt S cell off) (hrun : RowsRun rt S T tbs entry lc E src n vt cell Stp)
    (hs : src.Local)
    (hA : DispatchAt rt S T tbs off (rsJob E n vt entry) cell σ lines wp o m slot priv out J₀ I Stp) (hinv : RsInv E src lc T n m.dmem)
    (hn : 0 < E.rowsP.toNat) (hnw : ∀ w < T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8)
    (hb : ∀ stk mem, SiteBytes E src lc T n (dispOf rt S T tbs off (rsJob E n vt entry) cell σ lines 0 m slot priv Stp stk mem))
    (he : ∀ w < T, ¬ slotFull m.dmem (slotAddr E w)) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T (rsJob E n vt entry) 0 (rsEff E T src.row n) (LateFree σ wp T tbs) rt σ tbs off lines m
        { m with dmem := st.data.dmem } σ' lines') ∧
      Woken T wp σ.thr m.dmem st.data.dmem ∧
      (∀ q, RowsB E n q → st.data.dmem.get? q = some (rowsVal E src.row q)) ∧
      ((List.range T).map fun w ↦ sumsE (slotAcc st.data.dmem (slotAddr E w))).sum = (ProverAsm.Model.KeccakGkr.rowsAndSums n (rowE src.row)).2 ∧
      ∀ w < T, slotFull st.data.dmem (slotAddr E w) ∨ ∀ q, slotV E T w q → st.data.dmem.get? q = m.dmem.get? q) o := by
  classical
  have ewp := there_wp hA.there
  subst ewp
  have En := hA.entry (fun _ ↦ 0) m.dmem
  have hs0 := hb (fun _ ↦ 0) m.dmem
  have hT2 := hA.there.two
  have G := hinv.geo hn
  have F := rs_folds hs G
  have hmap : ∀ q, RsJ E src lc T n q → (m.dmem.get? q).isSome := fun q hq ↦ hinv.mapped hs hq
  refine (ClaimRunTls.dispatchOwn hd hA hrun F (fun stk mem ↦ (hb stk mem).jobOk hmap G.rowsN) hnw hinv).mono fun st hst ↦ ?_
  refine hst.imp_right fun ⟨hpc, hI, hw, hE, hwk⟩ ↦ ⟨hpc, hI, hw, hE, hwk, ?_⟩
  obtain ⟨σ', lines', hE⟩ := hE
  obtain ⟨cs, hti, hso⟩ := hE.run
  have hti' : Tiles T 0 (tasks n) cs := hti
  -- the job's bytes are as the claims leave them
  have hreal : ∀ q, RsJ E src lc T n q → st.data.dmem.get? q = (runClaims (rsEff E T src.row n) cs m.dmem).get? q := by
    intro q hq
    obtain ⟨o1, o2, o3, o4⟩ := hs0.off q hq
    have pool : InRange (reg m .rdi) poolBytes q → False := fun h ↦ o3 (.inl (.inl h))
    have hpnw : NoWrap (reg m .rdi) poolBytes := hA.pre.2.2.2.1
    have hwnw : NoWrap (BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8)) (workerBytes * T) :=
      (hA.rtAt.2.1.2.2 _ hA.there.live.2.1).2.1
    refine hso q ?_
    rintro (h | h | h | ⟨h, -⟩)
    · exact o1 h
    · refine pool ?_
      unfold NoWrap poolBytes at hpnw
      rcases h with h | h | h
      · unfold InRange poolBytes poolCounter at *; bv_omega
      · unfold InRange poolBytes poolEntry at *; bv_omega
      · unfold InRange poolBytes poolExited at *; bv_omega
    · rcases h with (h | ⟨i, -, hi, h⟩) | ⟨i, -, hi, h⟩
      · exact o3 (.inl (.inr (.inr (.inr (.inr ⟨hT2, h⟩)))))
      · exact o2 (.inr ⟨En.idsOk, i, hi, by rw [En.idAt]; exact h⟩)
      · refine o3 (.inl (.inr (.inl ⟨hT2, .inr (.inl ?_)⟩)))
        show InRange (BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8)) (workerBytes * T) q
        unfold NoWrap workerBytes at hwnw
        unfold InRange workerBytes at *
        bv_omega
    · rcases h with h | h | ⟨i, hi, h⟩
      · exact o4.1 h
      · have := hmap q hq
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
      · exact o4.2.2 i hi (.inr h)
  have hzero : ∀ w < T, slotAcc m.dmem (slotAddr E w) = (unredZero, unredZero) := fun w hw ↦ by
    unfold slotAcc slotSums
    rw [ite_eq_right (he w hw)]
    rfl
  -- worker `w`'s slot is as its own claims leave it
  have hslot : ∀ w < T, ∀ q, slotV E T w q →
      st.data.dmem.get? q = (runClaims (rsEff E T src.row n) (cs.filter (·.worker == w)) m.dmem).get? q := fun w hw q hq ↦
    (hreal q (.inr (.inr (slotV_slots hq)))).trans (F.run_own w cs hti'.claimOf _ _ (fun _ _ ↦ rfl) q hq)
  have hfw : ∀ w, ∀ c ∈ cs.filter (·.worker == w), c.worker = w := fun w c hc ↦ by simpa using (List.mem_filter.1 hc).2
  refine ⟨fun q hq ↦ ?_, ?_, fun w hw ↦ ?_⟩
  · rw [hreal q (.inr (.inl hq))]
    have hch := InChunk.of_rows G.rowsN hq
    set t := (q - E.rowsP).toNat / (96 * rowChunk)
    have ht : t < tasks n := by
      have := (inChunk_iff G.rowsN).1 hch
      unfold chunkLen at this
      unfold tasks
      unfold rowChunk at *
      omega
    have h4 := hti'.flatMap_tasks
    have hmem : t ∈ cs.flatMap claimTasks := by rw [h4]; exact List.mem_range'_1.2 ⟨Nat.zero_le _, by omega⟩
    obtain ⟨c, hc, htc⟩ := List.mem_flatMap.1 hmem
    have hP : rowsOf E n c q := rowsOf_iff.2 ⟨t, htc, hch⟩
    rw [F.run_ownBytes hP cs hti'.claimOf (hti'.sorted.imp .inl) hc]
    exact rsEff_rows G hP
  · refine slots_total src.row n hti' fun w hw ↦ ?_
    rw [slotAcc_congr fun q hq ↦ hslot w hw q ⟨hw, hq⟩, slotAcc_run hw _ _ (hfw w), hzero w hw]
  · rcases hf : cs.filter (·.worker == w) with _ | ⟨c, ks⟩
    · refine .inr fun q hq ↦ ?_
      rw [hslot w hw q hq, hf]
      rfl
    · refine .inl ?_
      rw [slotFull_congr fun q hq ↦ hslot w hw q ⟨hw, hq⟩]
      refine slotFull_run hw _ _ (hfw w) ?_
      rw [hf]
      exact List.cons_ne_nil _ _

#guard_axioms rows_dispatch

end

end ProverX64V3Clmul.KeccakGkr.RowsSums
