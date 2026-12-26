module

public import ProverX64V3Clmul.Pool.AllocDrain
public import ProverX64V3Clmul.Pool.PlanJob.Head
import ProverAsm.Heavy

/-!
# `Plan::new`'s dispatched job (x86-64): `drain`'s contract on it

`plan_drain`: `PlanDrainSpec` from the closure's contract (`PlanClaimSpec`) and `Pool.DrainKeepsClaims`, the
clause that the pool's `DrainSpec` lacks (OPEN hypothesis; its producer is a change of the trusted pool
contract, see `Pool/AllocDrain.lean`). The job in that clause's terms:

- `planRd`: what every claim reads, the lists and hints, the constants, the captures' words;
- claim `c` writes the slots of its tasks (`PlanEnv.Slots`);
- `PlanQ c bs`: its slots hold their parts in some `Vec`s whose blocks are `bs`, their names' bytes the hints'
  names'. It reads the slots, `bs` and the names (`planQ_frame`).

`tiles_glue` joins the claims' parts into one family over all the tasks.
-/

namespace ProverX64V3Clmul.Pool.PlanJob

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr)
open ProverAsm.Model.Execute (RHint numberTask)
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Runtime (BytesAt.of_same)

@[expose] public section

/-- **What every claim reads**, in the dispatch's entry memory `d0`. -/
def planRd [Kraken.Labels] (e : PlanEnv) (ls : List (List RHint × Nat)) (hp : Nat → BitVec 64)
    (d0 : DataMem) (p : BitVec 64) : Prop :=
  PlanReads d0 e ls hp p ∨ InRegions planConstRegions p ∨ ∃ w ∈ e.words, InRange w.1 8 p

/-- The slots claim `c` writes. -/
def planW (e : PlanEnv) (c : Claim) (p : BitVec 64) : Prop := e.Slots c.start c.stop p

/-- **What claim `c` leaves**, having kept the blocks `bs`: its tasks' parts. -/
def PlanQ (e : PlanEnv) (ls : List (List RHint × Nat)) (hp : Nat → BitVec 64) (d0 : DataMem)
    (c : Claim) (bs : List Region) (d : DataMem) : Prop :=
  ∃ hs : Nat → PartHdr, bs = (List.range' c.start (c.stop - c.start)).flatMap (fun t ↦ (hs t).blocks) ∧
    ∀ t, c.start ≤ t → t < c.stop → PartAt d (e.slot t) (hs t) (numberTask (taskHints ls t)) ∧
      PartNamesIn (HintNames d0 ls hp) d (hs t) (numberTask (taskHints ls t)).1

end

public section

/-! ## The slots -/

section
variable {e : PlanEnv} {a b n : Nat} {q : BitVec 64}

/-- A slot's address past an earlier one's. -/
theorem slot_add (h : a ≤ b) (i : Nat) :
    e.slot b + BitVec.ofNat 64 i = e.slot a + BitVec.ofNat 64 (56 * (b - a) + i) := by
  unfold PlanEnv.slot
  rw [DispKit.add_add_ofNat, DispKit.add_add_ofNat]
  exact congrArg (fun x ↦ e.slots + BitVec.ofNat 64 x) (by omega)

/-- The slots of `[a, b)` are some of `[0, n)`'s. -/
theorem slots_sub (hab : a < b) (hb : b ≤ n) (h : e.Slots a b q) : e.Slots 0 n q := by
  obtain ⟨i, hi, rfl⟩ := DispKit.eq_add_of_inRange h
  rw [slot_add (Nat.zero_le a)]
  exact DispKit.inRange_of_lt (n := 56 * (n - 0)) _ (by omega)

/-- A slot's byte is in the claim's that holds the task. -/
theorem slot_in {t : Nat} (h1 : a ≤ t) (h2 : t < b) (h : InRange (e.slot t) 56 q) : e.Slots a b q := by
  obtain ⟨i, hi, rfl⟩ := DispKit.eq_add_of_inRange h
  rw [slot_add h1]
  exact DispKit.inRange_of_lt (n := 56 * (b - a)) _ (by omega)

/-- The slots of `[a, b)`, as numbers. -/
theorem slots_num (hnw : NoWrap (e.slot 0) (56 * n)) (hab : a < b) (hb : b ≤ n) (h : e.Slots a b q) :
    (e.slot 0).toNat + 56 * a ≤ q.toNat ∧ q.toNat < (e.slot 0).toNat + 56 * b := by
  obtain ⟨i, hi, rfl⟩ := DispKit.eq_add_of_inRange h
  unfold NoWrap at hnw
  rw [slot_add (Nat.zero_le a), NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
  omega

end

/-! ## A part's bytes -/

/-- The block of a `Vec` with capacity. -/
theorem mem_block {h : VecHdr} {size i : Nat} (hi : i < h.cap.toNat) :
    (h.ptr, size * h.cap.toNat) ∈ h.block size := by
  unfold VecHdr.block
  rw [ite_eq_right fun h0 ↦ by rw [h0] at hi; simp at hi]
  exact List.mem_singleton_self _

/-- **A part stays**, with its names' place, in memory that agrees on its slot, its blocks and the bytes
`R` its names lie in. -/
theorem part_of_agree {R : BitVec 64 → Prop} {d d' : DataMem} {a : BitVec 64} {h : PartHdr}
    {part : List (String × Nat) × List Nat × Bool} (hp : PartAt d a h part)
    (hn : PartNamesIn R d h part.1) (hs : ∀ q, InRange a 56 q → d'.get? q = d.get? q)
    (hb : ∀ q, InRegions h.blocks q → d'.get? q = d.get? q) (hR : ∀ q, R q → d'.get? q = d.get? q) :
    PartAt d' a h part ∧ PartNamesIn R d' h part.1 := by
  obtain ⟨⟨c0, c8, c16, cle⟩, hcap, hnm, ⟨i0, i8, i16, ile⟩, hcap', hid, hpr⟩ := hp
  have nb : ∀ i < part.1.length, ∀ o < 24,
      d'.get? (h.names.ptr + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o) =
        d.get? (h.names.ptr + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o) := fun i hi o ho ↦
    hb _ ⟨_, List.mem_append_left _ (mem_block (Nat.lt_of_lt_of_le hi cle)),
      inRange_field (N := 24 * h.names.cap.toNat) h.names.ptr (by omega)⟩
  have ib : ∀ i < part.2.1.length, ∀ o < 4,
      d'.get? (h.ids.ptr + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 o) =
        d.get? (h.ids.ptr + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 o) := fun i hi o ho ↦
    hb _ ⟨_, List.mem_append_right _ (mem_block (Nat.lt_of_lt_of_le hi ile)),
      inRange_field (N := 4 * h.ids.cap.toNat) h.ids.ptr (by omega)⟩
  refine ⟨⟨⟨c0.of_agree fun k hk ↦ hs _ (DispKit.inRange_of_lt a (by omega)),
      c8.of_agree fun k hk ↦ hs _ (inRange_field a (o := 8) (by omega)),
      c16.of_agree fun k hk ↦ hs _ (inRange_field a (o := 16) (by omega)), cle⟩, hcap, fun i hi ↦ ?_,
    ⟨i0.of_agree fun k hk ↦ hs _ (inRange_field a (o := 24) (by omega)),
      i8.of_agree fun k hk ↦ hs _ (inRange_field2 a (o := 24) (o2 := 8) (by omega)),
      i16.of_agree fun k hk ↦ hs _ (inRange_field2 a (o := 24) (o2 := 16) (by omega)), ile⟩, hcap',
    fun i hi ↦ (hid i hi).of_agree fun k hk ↦ ib i hi k hk,
    hpr.of_agree fun k hk ↦ hs _ (inRange_field a (o := 48) (by omega))⟩, fun i hi ↦ ?_⟩
  · obtain ⟨⟨p, h0, h8, hbs, hnw⟩, hcnt⟩ := hnm i hi
    obtain ⟨p', hp', hrd⟩ := hn i hi
    have e : p' = p := BitVec.eq_of_toNat_eq (hp'.2.symm.trans h0.2)
    rw [e] at hrd
    refine ⟨⟨p, h0.of_agree fun k hk ↦ nb i hi k (by omega), h8.of_agree fun k hk ↦ ?_,
      BytesAt.of_same hbs fun k hk ↦ hR _ (hrd k (by rw [← utf8_length]; exact hk)), hnw⟩,
      hcnt.of_agree fun k hk ↦ ?_⟩
    · have := nb i hi (8 + k) (by omega)
      rw [← DispKit.add_add_ofNat] at this
      exact this
    · have := nb i hi (16 + k) (by omega)
      rw [← DispKit.add_add_ofNat] at this
      exact this
  · obtain ⟨p, hp, hr⟩ := hn i hi
    exact ⟨p, hp.of_agree fun k hk ↦ nb i hi k (by omega), hr⟩

/-- **The closure's constants are data memory.** -/
theorem planConsts_mapped [Kraken.Labels] {d : DataMem} (h : PlanConsts d) :
    ∀ r ∈ planConstRegions, Mapped d r.1 r.2 := by
  obtain ⟨h1, h2, h3, -, h5⟩ := h
  have hby : ∀ {a : BitVec 64} {bs : List UInt8}, BytesAt d a bs → Mapped d a bs.length :=
    fun hb i hi ↦ by rw [hb i hi]; rfl
  have hp1 := hby (h5 _ List.mem_cons_self).1
  have hp2 := hby (h5 (".LCPI273_0", List.replicate 16 HashTable.ctrlDeleted)
    (List.mem_cons_of_mem _ List.mem_cons_self)).1
  have h2' := hby h2
  have h3' := hby h3
  rw [List.length_replicate] at h2' h3'
  intro r hr
  simp only [planConstRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · intro i hi
    have hi' : i < 32 := hi
    rcases Nat.lt_or_ge i 8 with h8 | h8
    · exact h1.1 i h8
    · have := h2' (i - 8) (by omega)
      rw [DispKit.add_add_ofNat, show 8 + (i - 8) = i by omega] at this
      exact this
  · exact h3'
  · exact hp1
  · exact hp2

/-! ## The claims -/

/-- Lists built by functions that agree on the list are equal. -/
theorem flatMap_eq {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left h]

/-- **The claims' parts joined**: over a tiling of `[a, n)`, one family of parts for all the tasks, its
blocks the claims' in order. -/
theorem tiles_glue {T : Nat} {gs : Claim → List Region} {P : Nat → PartHdr → Prop} :
    ∀ {a n : Nat} {cs : List Claim}, Tiles T a n cs →
      (∀ c ∈ cs, ∃ hs : Nat → PartHdr,
        gs c = (List.range' c.start (c.stop - c.start)).flatMap (fun t ↦ (hs t).blocks) ∧
          ∀ t, c.start ≤ t → t < c.stop → P t (hs t)) →
      ∃ hs : Nat → PartHdr, cs.flatMap gs = (List.range' a (n - a)).flatMap (fun t ↦ (hs t).blocks) ∧
        ∀ t, a ≤ t → t < n → P t (hs t)
  | a, n, [], h, _ => by
    have h' : n ≤ a := h
    refine ⟨fun _ ↦ ⟨⟨0#64, 0#64⟩, ⟨0#64, 0#64⟩⟩, ?_, fun t h1 h2 ↦ absurd h2 (by omega)⟩
    rw [show n - a = 0 by omega]
    rfl
  | a, n, k :: ks, h, hQ => by
    obtain ⟨hs0, hlt, hle, -, ht⟩ := h
    obtain ⟨h1, e1, p1⟩ := hQ k List.mem_cons_self
    obtain ⟨h2, e2, p2⟩ := tiles_glue ht fun c hc ↦ hQ c (List.mem_cons_of_mem _ hc)
    rw [hs0] at e1 p1
    refine ⟨fun t ↦ if t < k.stop then h1 t else h2 t, ?_, fun t ha hn ↦ ?_⟩
    · have hr := List.range'_append (s := a) (m := k.stop - a) (n := n - k.stop) (step := 1)
      rw [show a + 1 * (k.stop - a) = k.stop by omega, show k.stop - a + (n - k.stop) = n - a by omega] at hr
      rw [List.flatMap_cons, e1, e2, ← hr, List.flatMap_append]
      congr 1
      · refine flatMap_eq fun t ht' ↦ ?_
        have := List.mem_range'_1.mp ht'
        dsimp only
        rw [ite_eq_left (by omega)]
      · refine flatMap_eq fun t ht' ↦ ?_
        have := List.mem_range'_1.mp ht'
        dsimp only
        rw [ite_eq_right (by omega)]
    · dsimp only
      split
      · exact p1 t ha (by assumption)
      · exact p2 t (by omega) hn

section
variable [Kraken.Labels] {e : PlanEnv} {ls : List (List RHint × Nat)} {hp : Nat → BitVec 64}
  {d0 : DataMem}

/-- **A claim's parts read only its slots, its blocks and what every claim reads.** -/
theorem planQ_frame {c : Claim} {bs : List Region} {d d' : DataMem}
    (hag : ∀ p, planRd e ls hp d0 p ∨ planW e c p ∨ InRegions bs p → d'.get? p = d.get? p)
    (h : PlanQ e ls hp d0 c bs d) : PlanQ e ls hp d0 c bs d' := by
  obtain ⟨hs, rfl, hpart⟩ := h
  refine ⟨hs, rfl, fun t h1 h2 ↦ part_of_agree (hpart t h1 h2).1 (hpart t h1 h2).2
    (fun q hq ↦ hag q (.inr (.inl (slot_in h1 h2 hq)))) (fun q hq ↦ hag q (.inr (.inr ?_)))
    fun q hq ↦ hag q (.inl (.inl hq.reads))⟩
  obtain ⟨r, hr, hq⟩ := hq
  exact ⟨r, List.mem_flatMap.mpr ⟨t, List.mem_range'_1.mpr (by omega), hr⟩, hq⟩

/-- A job's byte of the clause's is one of the job's (`PlanBytes`). -/
theorem planBytes_of {T n : Nat} {p : BitVec 64}
    (h : KeepJ T n (planRd e ls hp d0) (planW e) p) : PlanBytes e ls hp n d0 p := by
  rcases h with (h | h | h) | ⟨c, hc, h⟩
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · exact .inl (slots_sub hc.1 hc.2.1 h)

end

section
variable [Host] {rt : Runtime} {Sd S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {cell : BitVec 64}
  {Nm : BitVec 64 → Prop} {e : PlanEnv} {ls : List (List RHint × Nat)} {hp : Nat → BitVec 64}
  {σ : RtState} {lines : Nat → BitVec 64 × Nat} {m : MachineData}

/-- **The job is one whose claims keep their blocks** (`KeepJob`). -/
theorem plan_keepJob {n : Nat} (h : PlanMem rt S T tbs off Nm e ls hp n σ lines m) :
    KeepJob T n (planRd e ls hp m.dmem) (planW e) (PlanQ e ls hp m.dmem) where
  apart := fun c c' hc hc' hap p h1 h2 ↦ by
    have n1 := slots_num h.slots.2.1 hc.1 hc.2.1 h1
    have n2 := slots_num h.slots.2.1 hc'.1 hc'.2.1 h2
    unfold RangesApart at hap
    omega
  reads := fun c hc p h1 h2 ↦ by
    have hs := h.slotsApart p (slots_sub hc.1 hc.2.1 h1)
    rcases h2 with h2 | h2 | h2
    · exact hs.1 h2
    · exact hs.2.1 h2
    · exact hs.2.2 h2
  frame := fun _ _ _ _ _ hag hQ ↦ planQ_frame hag hQ

/-- **The closure on one claim** (`KeepJobSpec`), from `PlanClaimSpec`. -/
theorem plan_keepSpec (hcl : PlanClaimSpec rt Sd) {job : Job}
    (hd : job.data = e.env)
    (he : job.entry = Kraken.label! ProverX64V3Clmul.Execute.ExecutePlanClosure0.entryLabel)
    (h : PlanMem rt S T tbs off Nm e ls hp job.tasks σ lines m) :
    KeepJobSpec rt Sd T tbs off job cell (planRd e ls hp m.dmem) (planW e) (PlanQ e ls hp m.dmem) lines
      m.dmem := by
  intro c hc σ1
  rw [he]
  rintro m1 ⟨⟨hdi, hsi, hdx, hst, hal, hsJ, -, ⟨hk, hag⟩, -, hdf⟩, -, hrt, -, hoff⟩
  have sub : ∀ {q}, e.Slots c.start c.stop q → e.Slots 0 job.tasks q := fun hq ↦ slots_sub hc.1 hc.2.1 hq
  have jr : ∀ {q}, planRd e ls hp m.dmem q → KeepJ T job.tasks (planRd e ls hp m.dmem) (planW e) q :=
    fun hq ↦ .inl hq
  have js : ∀ {q}, e.Slots c.start c.stop q →
      KeepJ T job.tasks (planRd e ls hp m.dmem) (planW e) q := fun hq ↦ .inr ⟨c, hc, hq⟩
  have hrd : ∀ q, PlanReads m1.dmem e ls hp q → PlanReads m.dmem e ls hp q := fun q hq ↦
    planReads_of_agree (fun q hq ↦ hag q (.inl hq)) hq
  have hnw := h.slots.2.1
  have hcn := hc.2.1
  have hc0 := hc.1
  have hpre : PlanClaimPre rt Sd σ1 e ls hp c.start c.stop m1 := by
    refine ⟨⟨hst, hrt.1, hrt.2.1, fun p hp ↦ (hoff p (.inr hp)).1, hrt.2.2, fun l hl i hi hs ↦
        (hoff _ (.inr hs)).2.1 l hl i hi (DispKit.inRange_self _)⟩, hdf, hal, hdi.trans hd, hsi, hdx,
      Nat.le_trans hcn h.tasks,
      fun w hw ↦ ⟨(h.words w hw).1.of_agree fun i hi ↦
        hag _ (.inr (.inr ⟨w, hw, DispKit.inRange_of_lt w.1 hi⟩)), (h.words w hw).2⟩,
      listsAt_of_agree h.lists fun q hq ↦ hag q (.inl hq), h.count,
      planConsts_of_agree h.consts fun q hq ↦ hag q (.inr (.inl hq)), h.constsDisj,
      fun q hq ↦ (hoff q (.inl (jr (.inr (.inl hq))))).1,
      fun q hq ↦ ⟨fun hs ↦ (h.slotsApart q (sub hs)).2.1 hq, fun hs ↦ hsJ q hs (jr (.inr (.inl hq)))⟩,
      fun i hi ↦ hk _ (h.slots.1.isSome_of_inRange
        (sub (DispKit.inRange_of_lt (n := 56 * (c.stop - c.start)) _ hi))), ?_,
      fun l hl i hi hin ↦ h.slots.2.2 l hl i hi (sub hin),
      fun q hq ↦ hk q (h.reads q (hrd q hq)), fun q hq ↦ ?_⟩
    · have e1 : e.slot c.start = e.slot 0 + BitVec.ofNat 64 (56 * c.start) := by
        have := slot_add (e := e) (Nat.zero_le c.start) 0
        rw [BitVec.add_zero] at this
        exact this
      unfold NoWrap at hnw ⊢
      rw [e1, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
      omega
    · have hj : KeepJ T job.tasks (planRd e ls hp m.dmem) (planW e) q := by
        rcases hq with hq | hq | hq
        · exact js hq
        · exact jr (.inl (hrd q hq))
        · exact jr (.inr (.inr hq))
      exact ⟨(hoff q (.inl hj)).1, fun hs ↦ hsJ q hs hj, fun hs ↦
        ⟨fun hr ↦ (h.slotsApart q (sub hs)).1 (hrd q hr), (h.slotsApart q (sub hs)).2.2⟩⟩
  refine ((hcl σ1 e ls hp c.start c.stop).orStop m1 hpre).mono fun st hst' ↦ hst'.imp_left ?_
  rintro ⟨hpc, hsp, σ', hs, ⟨hsv, hinv, hla, hso, hown, hgot, hthr⟩, hdf', hhole, hno, hpart, hlive, hhand, hdis⟩
  refine ⟨hpc, hsp, σ', (List.range' c.start (c.stop - c.start)).flatMap (fun t ↦ (hs t).blocks),
    { saved := hsv
      df := hdf'
      hole := hhole
      rt := ⟨hinv, hla, hgot⟩
      threads := hthr
      gift := fun q hq ↦ ?_
      same := fun q hq ↦ hso q ?_
      live := hlive
      handed := hhand
      disj := hdis }, hs, rfl, fun t h1 h2 ↦ ⟨(hpart t h1 h2).1, (hpart t h1 h2).2.mono fun q hq ↦
        hq.of_agree fun i hi q hq ↦ hag q (.inl (.inr ⟨i, hi, .inl hq⟩))⟩⟩
  · rcases hown q hq with h' | h' | h'
    · exact .inl h'
    · exact .inr h'
    · exact absurd hq (hno q ⟨_, List.mem_singleton_self _, h'⟩)
  · rintro (h' | h' | h' | h')
    · exact hq (.inr (.inr (.inl h')))
    · exact hq (.inl h')
    · exact hq (.inr (.inl h'))
    · exact hq (.inr (.inr (.inr h')))

/-- **`drain(pool)` on `Plan::new`'s published job** (`PlanDrainSpec`), from the closure's contract and the
clause the pool's contract lacks (`hdr`, OPEN). -/
theorem plan_drain (hcl : PlanClaimSpec rt Sd) (hdr : DrainKeepsClaims rt Sd cell off) :
    PlanDrainSpec rt Sd T tbs off cell := by
  intro σ lines Nm e ls hp n w0 job hd ht he m ⟨hD, hin⟩
  subst ht
  have h := hin.mem
  refine (hdr T job w0 tbs lines σ (planRd e ls hp m.dmem) (planW e) (PlanQ e ls hp m.dmem)
    (plan_keepJob h) m ⟨plan_keepSpec hcl hd he h, hD, ⟨h.rt.2.1, h.rt.2.2.1, h.rt.2.2.2.2.1⟩, h.tls, ?_,
      fun p hq ↦ hin.offRt p (hq.imp_left planBytes_of), fun p hs hj ↦ (h.apart p (planBytes_of hj)).2 hs,
      fun p hq ↦ ?_⟩).mono fun st hst ↦ hst.imp_left ?_
  · intro p hq
    rcases planBytes_of hq with hq | hq | ⟨r, hr, hq⟩ | ⟨w, hw, hq⟩
    · exact h.slots.1.isSome_of_inRange hq
    · exact h.reads p hq
    · exact (planConsts_mapped h.consts r hr).isSome_of_inRange hq
    · exact (h.words w hw).1.1.isSome_of_inRange hq
  · obtain ⟨h1, h2, h3⟩ := hin.pool p hq
    exact ⟨h1, fun hj ↦ h2 (planBytes_of hj), h3⟩
  rintro ⟨hpc, hsp, cs, σ', gs, htl, hR, hQ⟩
  have hcl' := htl.claimOf
  obtain ⟨hs, hbl, hpart⟩ := tiles_glue (P := fun t hh ↦
    PartAt st.data.dmem (e.slot t) hh (numberTask (taskHints ls t)) ∧
      PartNamesIn (HintNames m.dmem ls hp) st.data.dmem hh (numberTask (taskHints ls t)).1) htl hQ
  have hbl' : cs.flatMap gs = planBlocks hs job.tasks := by
    rw [hbl, Nat.sub_zero]
    rfl
  have hstep : RtStep rt T tbs off σ lines σ' lines m st.data := by
    refine hR.rtStep h.tls fun i hi q hq ↦ ⟨fun hs' ↦ (h.cells i hi q hq).1 ?_, ?_⟩
    · unfold scratch InRange at hs'
      unfold scratchRet InRange
      omega
    · rintro (h' | ⟨c, hc, h'⟩)
      · exact (hin.pool q (.inl (InRange.of_off hD.2.2.2.1 (by decide) h'))).1.2.2 i hi (.inl hq)
      · exact (h.cells i hi q hq).2 (slots_sub (hcl' c hc).1 (hcl' c hc).2.1 h')
  rw [hbl'] at hR
  refine ⟨hpc, hsp, hR.saved, hR.df, σ', lines, hstep, fun q hq ↦ hR.same q ?_, rfl, hR.hole, ?_, hs,
    fun t ht ↦ ⟨(hpart t (Nat.zero_le t) ht).1, (hpart t (Nat.zero_le t) ht).2.mono h.names⟩,
    fun b ↦ (hR.live b).trans ⟨fun h' ↦ h'.imp_left (·.1), fun h' ↦ h'.imp_left fun h1 ↦
      ⟨h1, List.not_mem_nil⟩⟩, fun b hb ↦ handed_zero (hR.handed b hb), hR.disj⟩
  · rintro (h' | (h' | ⟨c, hc, h'⟩) | h' | h')
    · exact hq (.inl h')
    · exact hq (.inr (.inl h'))
    · exact hq (.inr (.inr (.inl (slots_sub (hcl' c hc).1 (hcl' c hc).2.1 h'))))
    · exact hq (.inr (.inr (.inr (.inl h'))))
    · exact hq (.inr (.inr (.inr (.inr (.inl h')))))
  · rintro q ⟨r, hr, hq⟩ ho
    rw [List.mem_singleton] at hr
    subst hr
    rcases hR.gift q ho with h' | h'
    · exact (h.apart q (.inl hq)).1 h'
    · exact DispKit.not_isNone_of_isSome (h.slots.1.isSome_of_inRange hq) h'

#guard_axioms plan_drain

end

end

end ProverX64V3Clmul.Pool.PlanJob
