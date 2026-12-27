module

public import ProverAsm.Contract.Commit.SinkPlace
public import ProverAsm.Runtime.BarFix
public import ProverAsm.Runtime.Sites.Commit.Merkle
import ProverAsm.Heavy

/-!
# What a dispatch of the sink's claims leaves, as the sink's effects

`SinkLeft` (`SinkPlace.lean`) speaks of the machine's start `D.mem` and of the model's state after an interleaving. A
caller needs the sink's effects one after the other, on its own memory `e`. The two memories differ in bytes `G` off the
job: at least on the claims' stacks, which the machine puts at any legal place.

- `runBlocks`: the sink's effects on the blocks `bs`, one after the other. `runBlocks_eq` is `sinkRun`.
- `runBlocks_rel`: the effects from two memories that differ on `G` differ on `G` (`SinkRel`), from
  `SinkJob.Composes` and `SinkJob.Steps`. `runBlocks_off`: they keep the bytes off the job, its heap and `Fresh`.
- `SinkLeft.rel`: the machine's memory is the effects on `e` up to `Same`, but for `G` and `SinkFree`, and not on the
  job's bytes. A block that the sink hands out is in the job's heap, so no new block is in the frame.
- `SinkLeft.real`: the same on the real memory when the wait is over, with the runtime's step, the new blocks and the
  job's heap.

`SinkFree` has the pool's parker words (`Disp.Ctr`), which a worker's thread can write at any time. `DrainPostAnyOrder`
has no place for them, so the end is not stated in its form. `transform`'s post has one (`DispatchMem`).
-/

namespace ProverAsm.Contract.Commit

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- The sink's effects on the blocks `bs`, in order: block `b` is handed the rows `blk b`. -/
def runBlocks (j : SinkJob) (blk : Nat → List K) (bs : List Nat) (d : DataMem) : DataMem :=
  bs.foldl (fun d b ↦ j.eff b (blk b) d) d

/-- The sink can take block `b` of `2 ^ k` rows in `d`. -/
def BlockOk (j : SinkJob) (k : Nat) (blk : Nat → List K) (d : DataMem) (b : Nat) : Prop :=
  j.Pre b (blk b) d ∧ ¬ j.Done d b ∧ j.Fits k b (blk b).length d

/-- **The bytes that a dispatch leaves unstated**: the stacks, the pool's words that move, and the scratches' cells. -/
def SinkFree (D : Disp) (q : BitVec 64) : Prop :=
  D.Stacks q ∨ D.Ctr q ∨ ∃ w < D.T, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q

end

public section

/-! ## The effects in a row -/

section
variable {j : SinkJob} {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {k : Nat} {blk : Nat → List K}

theorem runBlocks_snoc (l : List Nat) (b : Nat) (d : DataMem) :
    runBlocks j blk (l ++ [b]) d = j.eff b (blk b) (runBlocks j blk l d) := by
  unfold runBlocks
  rw [List.foldl_append]
  rfl

/-- `runBlocks` is `sinkRun`, for the finished rows. -/
theorem runBlocks_eq {N start numNtts : Nat} {lane : Nat → Array K} : ∀ (bs : List Nat) (d : DataMem),
    runBlocks j (blockRows N start numNtts k lane) bs d = sinkRun j.eff N start numNtts k lane bs d
  | [], _ => rfl
  | _ :: bs, _ => runBlocks_eq bs _

/-- **The effects keep the bytes off the job, its heap and `Fresh`.** -/
theorem runBlocks_off (hc : j.Composes J H) {q : BitVec 64} (hj : ¬ J q) (hf : ¬ j.Fresh q) :
    ∀ (bs : List Nat) (d : DataMem), ¬ HeapAt H d q → (runBlocks j blk bs d).get? q = d.get? q
  | [], _, _ => rfl
  | b :: bs, d, hh => by
    have h1 : ¬ HeapAt H (j.eff b (blk b) d) q := fun h ↦ (hc.heap _ _ _ _ h).elim hh hf
    exact (runBlocks_off hc hj hf bs _ h1).trans (hc.writes _ _ _ q fun h ↦ h.elim hj h1)

/-- **The effects in a row from two memories** `x` and `e` that are the same up to `Same`, but for `G` off the job's
bytes: the results are so too, and the effects from `x` keep the invariant and the other blocks ready. -/
theorem runBlocks_rel (hc : j.Composes J H) (hst : j.Steps) : ∀ (bs : List Nat) (x e : DataMem) (G : BitVec 64 → Prop),
    bs.Nodup → (∀ b ∈ bs, 2 ^ k ∣ b) → (∀ b ∈ bs, BlockOk j k blk x b) → j.Inv x →
    (∀ q, G q → ¬ J q ∧ ¬ HeapAt H x q) → SinkRel j G x e →
    ∃ G' : BitVec 64 → Prop, (∀ q, G' q → G q) ∧ (∀ q, G' q → ¬ J q ∧ ¬ HeapAt H (runBlocks j blk bs x) q) ∧
      SinkRel j G' (runBlocks j blk bs x) (runBlocks j blk bs e) ∧
      ∀ b, 2 ^ k ∣ b → b ∉ bs → BlockOk j k blk x b → BlockOk j k blk (runBlocks j blk bs x) b
  | [], _, _, G, _, _, _, _, hG, hrel => ⟨G, fun _ h ↦ h, hG, hrel, fun _ _ _ h ↦ h⟩
  | b :: bs, x, e, G, hnd, hdv, hok, hinv, hG, hrel => by
    obtain ⟨hnb, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hp, hd, hf⟩ := hok b List.mem_cons_self
    obtain ⟨i1, -, i3⟩ := hst k b (blk b) x (hdv b List.mem_cons_self) hinv hp hd hf
    have hs := hc.step G (fun _ ↦ False) b (blk b) x e (j.eff b (blk b) x) hp hG (fun _ h ↦ h.elim) hrel
      ⟨_, hc.refl _, fun _ _ ↦ rfl⟩
    have next : ∀ g, 2 ^ k ∣ g → g ≠ b → BlockOk j k blk x g → BlockOk j k blk (j.eff b (blk b) x) g :=
      fun g hg hne ⟨a1, a2, a3⟩ ↦
        have ⟨b1, b2, b3⟩ := i3 g (blk g) hg hne
        ⟨b3 a1, b1 a2, b2 _ a3⟩
    obtain ⟨G', g1, g2, g3, g4⟩ := runBlocks_rel hc hst bs _ _ _ hnd'
      (fun g hg ↦ hdv g (List.mem_cons_of_mem _ hg))
      (fun g hg ↦ next g (hdv g (List.mem_cons_of_mem _ hg)) (fun e ↦ hnb (e ▸ hg)) (hok g (List.mem_cons_of_mem _ hg)))
      i1 (by
        rintro q (⟨hq, hn⟩ | h)
        · exact ⟨(hG q hq).1, fun ⟨b', hb', hin⟩ ↦ hn ⟨b', hb', fun h0 ↦ (hG q hq).2 ⟨b', h0, hin⟩, hin⟩⟩
        · exact h.elim) hs
    exact ⟨G', fun q hq ↦ ((g1 q hq).resolve_right id).1, g2, g3, fun g hg hn hb ↦
      g4 g hg (fun h ↦ hn (List.mem_cons_of_mem _ h)) (next g hg (fun e ↦ hn (by rw [e]; exact List.mem_cons_self)) hb)⟩

/-- Claims that run blocks in order run the blocks of all of them in order. -/
theorem runClaims_blocks_flat (be : Nat → DataMem → DataMem) : ∀ (π : List Claim) (d : DataMem),
    runClaims (claimEff be) π d = (π.flatMap claimTasks).foldl (fun d i ↦ be i d) d
  | [], _ => rfl
  | c :: π, d => by
    show runClaims (claimEff be) π (claimEff be c d) = _
    rw [runClaims_blocks_flat be π, List.flatMap_cons, List.foldl_append]
    rfl

theorem exists_snoc {α : Type} {l : List α} (h : l ≠ []) : ∃ l' b, l = l' ++ [b] := by
  cases e : l.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp e) h
  | cons b t => exact ⟨t.reverse, b, by rw [← List.reverse_reverse l, e, List.reverse_cons]⟩

end

/-! ## The end of the dispatch -/

section
variable [Host] {Loc : Type} {D : Disp} {P : SinkParts Loc} {steps : Claim → List (DataMem × Loc → DataMem × Loc)}
  {l0 : Claim → Loc} {γ : Ghost} {M : DataMem} {cs : List Claim} {s : DataMem × (Claim → Loc)}

/-- **The machine's memory is the sink's effects**, on the blocks in some order `bs`, from any memory `e` that `D.mem`
is up to `Same`, but for bytes `G` off the job. The frame is `G` and `SinkFree`, but not on the job's bytes, its heap
with them. -/
theorem SinkLeft.rel (L : SinkLeft D P steps l0 P.j.Same γ M cs s) (Jp : JobPlace D P) {Pre : DataMem → Prop}
    {be : Nat → DataMem → DataMem} (hlin : Linearizable Pre P.j.Same steps l0 (claimEff be) D.T) (hpre : Pre D.mem)
    (hbe : ∀ i d, be i d = P.j.eff (P.first + i * 2 ^ P.k) (P.blk (P.first + i * 2 ^ P.k)) d)
    (hc : P.j.Composes P.J P.H) (hst : P.j.Steps)
    (htr : ∀ d d' d'', P.j.Same d d' → P.j.Same d' d'' → P.j.Same d d'')
    (hag : ∀ d d', P.j.Same d d' → ∀ q, ¬ P.J q → ¬ P.j.Fresh q →
      ¬ (∃ w < D.T, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q) → d.get? q = d'.get? q)
    (h0 : D.first = 0) (hn : 0 < D.job.tasks) (hdv : 2 ^ P.k ∣ P.first) (hinv : P.j.Inv D.mem)
    (hok : ∀ i < D.job.tasks, BlockReady P.j P.first P.k P.blk i D.mem) {G : BitVec 64 → Prop} {e : DataMem}
    (hG : ∀ q, G q → ¬ P.J q ∧ ¬ HeapAt P.H D.mem q) (hrel : SinkRel P.j G D.mem e) :
    ∃ bs : List Nat, bs.Perm ((List.range D.job.tasks).map fun i ↦ P.first + i * 2 ^ P.k) ∧
      SinkRel P.j (fun q ↦ (G q ∨ SinkFree D q) ∧ ¬ JobByte P.J P.H M q) M (runBlocks P.j P.blk bs e) := by
  obtain ⟨ι, hι, hs⟩ := L.ran
  obtain ⟨π, hπ, hsame⟩ := hlin.2 _ _ _ L.tiles ι hι _ hpre
  obtain ⟨bs, hbs⟩ : ∃ bs, bs = (π.flatMap claimTasks).map fun i ↦ P.first + i * 2 ^ P.k := ⟨_, rfl⟩
  have hrun : runClaims (claimEff be) π D.mem = runBlocks P.j P.blk bs D.mem := by
    rw [runClaims_blocks_flat, hbs]
    unfold runBlocks
    rw [List.foldl_map]
    exact congrArg (fun f ↦ List.foldl f D.mem (π.flatMap claimTasks)) (funext fun d ↦ funext fun i ↦ hbe i d)
  have hperm : bs.Perm ((List.range D.job.tasks).map fun i ↦ P.first + i * 2 ^ P.k) := by
    have h := hπ.flatMap_right claimTasks
    rw [L.tiles.flatMap_tasks, h0, Nat.sub_zero, ← List.range_eq_range'] at h
    rw [hbs]
    exact h.map _
  have hpos : 0 < 2 ^ P.k := Nat.two_pow_pos _
  have hnd : bs.Nodup := hperm.nodup_iff.mpr (List.Pairwise.map _
    (fun a b hne h ↦ hne (Nat.eq_of_mul_eq_mul_right hpos (Nat.add_left_cancel h))) List.nodup_range)
  have hall : ∀ b ∈ bs, 2 ^ P.k ∣ b ∧ BlockOk P.j P.k P.blk D.mem b := fun b hb ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hb)
    exact ⟨Nat.dvd_add hdv (Nat.dvd_mul_left _ _), hok i (List.mem_range.mp hi)⟩
  have hne : bs ≠ [] := fun h ↦ by
    have h1 := hperm.length_eq
    rw [h, List.length_map, List.length_range, List.length_nil] at h1
    omega
  obtain ⟨d, hd, hM⟩ := L.model
  have hdr : P.j.Same d (runBlocks P.j P.blk bs D.mem) := htr _ _ _ hd (by rw [hs, ← hrun]; exact hsame)
  clear hrun hbs
  obtain ⟨l, b, rfl⟩ := exists_snoc hne
  obtain ⟨hbl, hl⟩ := List.nodup_cons.mp ((List.perm_append_singleton b l).nodup_iff.mp hnd)
  have hbm : b ∈ l ++ [b] := List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨G', g1, g2, g3, g4⟩ := runBlocks_rel (k := P.k) (blk := P.blk) hc hst l D.mem e G hl
    (fun g hg ↦ (hall g (List.mem_append_left _ hg)).1) (fun g hg ↦ (hall g (List.mem_append_left _ hg)).2) hinv hG hrel
  have hpb := (g4 b (hall b hbm).1 hbl (hall b hbm).2).1
  -- the last effect, on the machine's memory
  have hF : SinkRel P.j (fun q ↦ SinkFree D q ∧ ¬ JobByte P.J P.H M q) M
      (P.j.eff b (P.blk b) (runBlocks P.j P.blk l D.mem)) := by
    refine ⟨d, by rw [← runBlocks_snoc]; exact hdr, fun q hq ↦ ?_⟩
    by_cases hj : JobByte P.J P.H M q ∨ P.j.Fresh q
    · exact hM q hj
    have hnj : ¬ JobByte P.J P.H M q := fun h ↦ hj (.inl h)
    have hnf : ¬ P.j.Fresh q := fun h ↦ hj (.inr h)
    have hfr : ¬ SinkFree D q := fun h ↦ hq ⟨h, hnj⟩
    have hh0 : ¬ HeapAt P.H D.mem q := fun ⟨x, hx, hin⟩ ↦ hnj (.inr ⟨x, L.old x hx, hin⟩)
    have e1 : d.get? q = D.mem.get? q := (hag d _ hdr q (fun h ↦ hnj (.inl h)) hnf fun h ↦ hfr (.inr (.inr h))).trans
      (runBlocks_off hc (fun h ↦ hnj (.inl h)) hnf _ _ hh0)
    have e2 : M.get? q = D.mem.get? q := by
      by_cases hid : D.Id q
      · exact L.ids q hid
      · refine L.same q ?_
        rintro ((h | h | h) | h | h | h | h | h)
        · exact hfr (.inl h)
        · exact hid h
        · exact hfr (.inr (.inl h))
        · exact hnf (Jp.src q h)
        · exact hnj (.inl h)
        · exact hnf h
        · exact hh0 h
        · exact hfr (.inr (.inr h))
    exact e2.trans e1.symm
  obtain ⟨d2, h1, h2⟩ := hc.step G' (fun q ↦ SinkFree D q ∧ ¬ JobByte P.J P.H M q) b (P.blk b) _ _ M hpb g2
    (fun q hq ↦ ⟨fun h ↦ hq.2 (.inl h), fun h ↦ hq.2 (.inr h)⟩) g3 hF
  refine ⟨l ++ [b], hperm, d2, by rw [runBlocks_snoc]; exact h1, fun q hq ↦ h2 q fun h ↦ hq ?_⟩
  rcases h with ⟨hg, hnh⟩ | ⟨hf, hj⟩
  · refine ⟨.inl (g1 q hg), ?_⟩
    rintro (hj | ⟨x, hx, hin⟩)
    · exact (g2 q hg).1 hj
    · exact hnh ⟨x, hx, fun h0 ↦ (g2 q hg).2 ⟨x, h0, hin⟩, hin⟩
  · exact ⟨.inr hf, hj⟩

/-- **The end on the real memory `d`** when the wait is over: the runtime's step to some lines, each new block in the
job's heap or a worker's line, the heap in place and as in the machine, and the job's bytes as in the machine and off
what the pool uses. So what
the machine's memory is up to `Same`, the real memory is too, but for the stacks and the pool's counts (`hR`). -/
theorem SinkLeft.real {Same : DataMem → DataMem → Prop} (L : SinkLeft D P steps l0 Same γ M cs s) (Jp : JobPlace D P)
    (hr : HeapReads P.J P.H) {i : Nat} {d : DataMem} (E : EntryAt D)
    (Pl : ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem) (hd : EndMem D.S D.T D.stk D.m i M d) :
    ∃ lines', P.H d = P.H M ∧ RtStep D.rt D.T D.tbs D.off D.σ D.lines γ.rt lines' D.m { D.m with dmem := d } ∧
      NewLiveIn D.σ γ.rt D.T D.lines lines' (P.H d) ∧ JobHeap γ.rt D.T D.tbs D.off lines' P.H d ∧
      HoleKept D.m { D.m with dmem := d } ∧ KeptOff (RtMem D.σ D.T D.lines D.m.dmem) D.m.dmem d ∧
      (∀ q, JobByte P.J P.H d q → ¬ D.Local q ∧ ¬ D.Barred q ∧ (d.get? q).isSome ∧ ¬ γ.rt.own q) ∧
      ∀ (R : BitVec 64 → Prop) (e : DataMem), SinkRel P.j (fun q ↦ R q ∧ ¬ JobByte P.J P.H M q) M e →
        SinkRel P.j (fun q ↦ (R q ∨ D.Stacks q ∨ Counts (reg D.m .rdi) q) ∧ ¬ JobByte P.J P.H d q) d e := by
  obtain ⟨lines', h1, h2, h3, h4, h5⟩ := L.runtime E Pl hd
  have byte := fun {q} (hq : JobByte P.J P.H M q) ↦
    Jp.byte (E.ok Pl) L.since L.ghost (fun x hx ↦ (L.heap x hx).2) (fun x hx ↦ (L.heap x hx).1) hq
  have hjob : ∀ q, JobByte P.J P.H M q → d.get? q = M.get? q := fun q hq ↦ by
    obtain ⟨⟨a1, -, -, -, a2, -⟩, -⟩ := byte hq
    exact hd.eq (fun h ↦ a1 (.inl (.inl h))) fun h ↦ a2 (.inl (.inl (counts_pool h)))
  obtain ⟨eH, hiff⟩ := jobByte_same hr hjob
  refine ⟨lines', eH, h2, by rw [eH]; exact h3, fun b hb ↦ ?_, h4, h5, fun q hq ↦ ?_,
    fun R e ⟨d2, k1, k2⟩ ↦ ⟨d2, k1, fun q hq ↦ ?_⟩⟩
  · have hb : b ∈ P.H M := by rw [← eH]; exact hb
    have hl := (L.heap b hb).1.1
    refine ⟨hl, fun p hp ↦ ?_⟩
    obtain ⟨⟨-, -, a3, -, -, a6⟩, a7, -⟩ := byte (.inr ⟨b, hb, hp⟩)
    refine ⟨a3, fun l hl' i hi hin ↦ L.ghost.1.2.2.2.1 b hl l hl' i hi (by rw [BarFix.one hin]; exact hp), ?_⟩
    rintro w hw (h | h)
    · exact a7 w hw h
    · exact a6 w hw ⟨lineBlock (lines' w), by rw [h1 w hw]; exact mem_lineTok.2 ⟨rfl, line_pos h⟩, h⟩
  · have hq' := (hiff q).1 hq
    obtain ⟨⟨a1, b1, b2, -, a2, -⟩, -⟩ := byte hq'
    exact ⟨a1, a2, by rw [hjob q hq']; exact b1, b2⟩
  · by_cases hs : D.Stacks q ∨ Counts (reg D.m .rdi) q
    · by_cases hj : JobByte P.J P.H d q
      · have hj' := (hiff q).1 hj
        exact (hjob q hj').trans (k2 q fun h ↦ h.2 hj')
      · exact absurd ⟨.inr hs, hj⟩ hq
    · refine (hd.eq (fun h ↦ hs (.inl (.inl h))) fun h ↦ hs (.inr h)).trans (k2 q fun h ↦ hq ?_)
      exact ⟨.inl h.1, fun hj ↦ h.2 ((hiff q).1 hj)⟩

end

end

#guard_axioms runBlocks_rel
#guard_axioms runBlocks_off
#guard_axioms SinkLeft.rel
#guard_axioms SinkLeft.real

end ProverAsm.Contract.Commit
