module

public import ProverAsm.Bus.X64.Products.Kit.Site
public import ProverAsm.Bus.X64.Products.Slots.Confined
public import ProverAsm.Bus.X64.Products.Chunks.Confined
import ProverAsm.Heavy

/-!
# The pool jobs of `prove_products_with` at a dispatch inlined in it

`chunks_job`, `slots_job`: a confined job (`ChunksRunIn`, `SlotRunIn`) as `ProverAsm.Runtime.X64.DispSite` takes it (`JobTo`), from the job's invariant at the publication and the place of its bytes.
Their end is `Ran`: each byte of the job is as some order of the claims leaves it. `chunks_ran`, `slots_ran` read the results from it.
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Runtime.X64.DispSite

@[expose] public section

/-- **The claims of a dispatch ran**, from `drain`'s call `m` to the memory `d`: in some order of them, each byte that the dispatch itself does not change is as their effects leave it. -/
def Ran [Kraken.Labels] (Sd T : Nat) (σ : RtState) (l : Nat → BitVec 64 × Nat) (wp : BitVec 64) (sc : Scratches) (eff : Claim → DataMem → DataMem) (n : Nat) (m : MachineData) (d : DataMem)
    (_ : RtState) (_ : Nat → BitVec 64 × Nat) : Prop :=
  ∃ cs, Tiles T 0 n cs ∧ ∀ q, ¬ Hole Sd T σ l (LateFree σ wp T sc.tbs) m q → d.get? q = (runClaims eff cs m.dmem).get? q

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {Sd T : Nat} {σ σ1 : RtState} {wp : BitVec 64} {sc : Scratches} {l l1 : Nat → BitVec 64 × Nat} {job : Job} {eff : Claim → DataMem → DataMem}
  {Wr : BitVec 64 → Prop} {m : MachineData} {d : DataMem}

/-- What the pool's contract leaves is a job's end at a site. -/
theorem jobEnd_of (h : DrainEnd Sd T job 0 eff (LateFree σ wp T sc.tbs) rt σ sc.tbs sc.off l m { m with dmem := d } σ1 l1)
    (hoff : ∀ cs, Tiles T 0 job.tasks cs → SameOutside m.dmem (runClaims eff cs m.dmem) Wr) :
    JobEnd rt T wp sc Sd l σ Wr (Ran Sd T σ l wp sc eff job.tasks) m d σ1 l1 := by
  obtain ⟨cs, ht, hs⟩ := h.run
  have key : ∀ q, ¬ Hole Sd T σ l (LateFree σ wp T sc.tbs) m q → d.get? q = (runClaims eff cs m.dmem).get? q := fun q hq ↦
    hs q fun hx ↦ hq (hx.imp_right (.imp_right (.imp_right And.left)))
  exact ⟨h.step, h.hole, h.saved.2, fun q hq hw ↦ (key q hq).trans (hoff cs ht q hw), cs, ht, key⟩

end

/-- The first claim of a job that has a task. -/
theorem claim_first {T n : Nat} (hT : 0 < T) (h0 : 0 < n) : ClaimOf T n ⟨0, 1, 0⟩ := ⟨Nat.one_pos, h0, hT⟩

/-- **The place of a job's bytes**, from what the site shows of them. -/
theorem jobPlace_of [Kraken.Labels] {D : Disp} {J Wr : BitVec 64 → Prop} {R : Claim → BitVec 64 → Prop} (h : JobOk D J R fun _ ↦ Wr) (hT : 0 < D.T) (h0 : 0 < D.job.tasks) : JobPlace D J Wr :=
  ⟨h.mapped, h.off, fun q hq ↦ h.writes _ q (claim_first hT h0) hq⟩

/-! ## `chunks_mut` -/

section
variable {y : ChunksView} {vals : Nat → List E}

/-- **The effects of a tiling**, byte by byte: each chunk is its task's values, and the rest is as before. -/
theorem runClaims_chunks (hF : y.Fits vals) (hnw : y.dst.toNat + 24 * y.len < 2 ^ 64) {T : Nat} : ∀ {a n : Nat} {cs : List Claim}, Tiles T a n cs → ∀ (d : DataMem) (q : BitVec 64),
    ((∀ t, a ≤ t → t < n → ¬ y.ChunkAt t q) → (runClaims (y.eff vals) cs d).get? q = d.get? q) ∧
      ∀ t, a ≤ t → t < n → y.ChunkAt t q → (runClaims (y.eff vals) cs d).get? q = some (y.byte vals t q)
  | a, n, [], h, d, q => ⟨fun _ ↦ rfl, fun t (h1 : a ≤ t) (h2 : t < n) ↦ absurd (Nat.lt_of_lt_of_le h2 (show n ≤ a from h)) (Nat.not_lt.mpr h1)⟩
  | a, n, k :: cs, ⟨h1, h2, h3, h4, h5⟩, d, q => by
    have ih := runClaims_chunks hF hnw h5 (y.eff vals k d) q
    refine ⟨fun hn ↦ ?_, fun t t1 t2 ht ↦ ?_⟩
    · rw [runClaims, ih.1 fun t t1 t2 ↦ hn t (by omega) t2]
      exact ChunksView.get?_eff_out hF hnw k d fun ⟨t, t1, t2, ht⟩ ↦ hn t (by omega) (by omega) ht
    · rw [runClaims]
      by_cases hk : k.stop ≤ t
      · exact ih.2 t hk t2 ht
      · rw [ih.1 fun t' t1' _ ht' ↦ ChunksView.chunkAt_apart (by omega) ht ht', ChunksView.eff_eq]
        -- The task's write is the last one at its chunk.
        have hs : ∀ (l : List Nat), t ∈ l → ∀ d : DataMem, (l.foldl (fun d t ↦ y.put vals t d) d).get? q = some (y.byte vals t q) := fun l hl d ↦ by
          induction l generalizing d with
          | nil => exact absurd hl List.not_mem_nil
          | cons t' l ih =>
            rw [List.foldl_cons]
            by_cases hm : t ∈ l
            · exact ih hm _
            · obtain rfl := (List.mem_cons.mp hl).resolve_right hm
              rw [ChunksView.puts_out hF hnw l _ q fun t' ht' h' ↦ ChunksView.chunkAt_apart (fun e : t = t' ↦ hm (e ▸ ht')) ht h', ChunksView.get?_put hF hnw, ite_eq_left ht]
        exact hs _ (ChunksView.mem_range'_iff.mpr ⟨by omega, by omega⟩) d

end

section
variable [Host] {C : SiteC} {rt : Runtime} {S Sd : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell F : BitVec 64} {sc : Scratches} {mE : MachineData} {l : Nat → BitVec 64 × Nat} {s : MachineData}
  {stop : MachineState → Prop} {i : Fin 6} {P : DataMem → Prop} {inputs : BitVec 64 → Prop}

/-- The job's invariant speaks of the job's bytes alone. -/
theorem chunks_good {y : ChunksView} {d d' : DataMem} (h : y.Good P inputs d) (hs : ∀ q, y.Bytes inputs q → d'.get? q = d.get? q) : y.Good P inputs d' := by
  obtain ⟨⟨hw, hdm, hnw, hpos⟩, hro, hrd, hap⟩ := h
  refine ⟨⟨fun w hw' ↦ ?_, fun i hi ↦ ?_, hnw, hpos⟩, fun t ht ↦ ?_, fun d'' hd'' ↦ ?_, hap⟩
  · obtain ⟨h1, h2, h3⟩ := hw w hw'
    exact ⟨h1.of_agree fun i hi ↦ hs _ (.inl (.inr ⟨w, hw', inRange_ofNat hi (by decide)⟩)), h2, h3⟩
  · rw [hs _ (.inl (.inl (inRange_ofNat hi (by omega))))]
    exact hdm i hi
  · obtain ⟨h1, h2, h3⟩ := hro t ht
    refine ⟨fun i hi ↦ ?_, h2, h3⟩
    rw [hs _ (.inr (.inl ⟨_, List.mem_map_of_mem ht, inRange_ofNat hi (by unfold NoWrap at h2; omega)⟩))]
    exact h1 i hi
  · exact hrd d'' fun p hp ↦ (hd'' p hp).trans (hs p (.inr (.inr hp)))

/-- **A `chunks_mut` job at a site.** -/
theorem chunks_job {y : ChunksView} {vals : Nat → List E} (hd : DrainSpecMachine rt Sd cell sc.off) (hrun : ChunksRunIn rt Sd cell i y (addrOf C.vt) P inputs vals) (hF : y.Fits vals)
    (hgood : y.Good P inputs s.dmem) (hT : 0 < T) (h0 : 0 < y.tasks) (h62 : y.tasks < 2 ^ 62) (hdata : y.data = F + BitVec.ofNat 64 C.env)
    (hentry : VtableSlotAt mE.dmem (addrOf C.vt) vtableCall (Kraken.label! (trampoline i))) (htk : y.tasks = (C.tkVal s F).toNat)
    (hby : ∀ q, y.Bytes inputs q → JobByte C σ0 T pool wp cell sc mE F Sd l σ s q) (hwr : ∀ q, y.Dst q → ¬ scratchRet mE S q ∧ ¬ ReadOnly cell C.vt q) :
    JobTo C rt S σ0 T pool wp cell sc mE F Sd l σ ⟨y.data, addrOf C.vt, y.tasks, Kraken.label! (trampoline i)⟩ (y.Bytes inputs) (fun _ ↦ y.Rd inputs) (fun _ ↦ y.Dst)
      (Ran Sd T σ l wp sc (y.eff vals) y.tasks) y.Dst stop s where
  data := hdata
  vtable := rfl
  entry := hentry
  tasks := htk
  small := h62
  byte := hby
  reads := by
    rintro _ q - (h | h | h | h)
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr h))
    · exact .inr h
  writes := fun _ q _ h ↦ ⟨.inl (.inl h), h⟩
  wr := fun q hq ↦ ⟨(hwr q hq).1, (hby q (.inl (.inl hq))).pool, (hwr q hq).2⟩
  run := fun {o m slot out J₀ I} hA hm _ hJ ↦ by
    have hnw := hgood.1.2.2.1
    refine (ChunksRunIn.dispatch hd hA hrun hF (chunks_good hgood hm) fun stk mem ↦ jobPlace_of (hJ stk mem) hT h0).mono fun st hx ↦ hx.imp_right fun ⟨a, b, w, ⟨σ', l', hE⟩, hw⟩ ↦
      ⟨a, b, w, ⟨σ', l', jobEnd_of hE fun cs ht q hq ↦ (runClaims_chunks hF hnw ht m.dmem q).1 fun t _ _ h ↦ hq (ChunksView.chunkAt_dst h)⟩, hw, hE.ids wp ?_⟩
    exact hA.there.array.1

/-- **What a `chunks_mut` job leaves at a site's end**: each task's values at its chunk. -/
theorem chunks_ran {k : Nat} {y : ChunksView} {vals : Nat → List E} {σ1 : RtState} {l1 : Nat → BitVec 64 × Nat} {st : MachineState} (hF : y.Fits vals) (hnw : y.dst.toNat + 24 * y.len < 2 ^ 64)
    (hE : SiteTo C k rt T pool wp cell sc F Sd l σ (y.Bytes inputs) (Ran Sd T σ l wp sc (y.eff vals) y.tasks) y.Dst s σ1 l1 st) {t : Nat} (ht : t < y.tasks) :
    EsAt st.data.dmem (off y.dst (24 * (y.chunk t).1)) (vals t) := by
  obtain ⟨m, d, ⟨cs, hc, hv⟩, -, hh, hj, -⟩ := hE.ends
  have key : ∀ q, y.ChunkAt t q → st.data.dmem.get? q = some (y.byte vals t q) := fun q hq ↦ by
    have hJ : y.Bytes inputs q := .inl (.inl (ChunksView.chunkAt_dst hq))
    rw [hj q hJ, hv q (hh q hJ), (runClaims_chunks hF hnw hc m.dmem q).2 t (Nat.zero_le _) ht hq]
  have hlen : ((vals t).flatMap E.toBytes).length = 24 * (y.chunk t).2 := by rw [ChunksView.length_flatMap_toBytes, hF t]
  have hle := ChunksView.chunk_snd_le y t
  refine ⟨?_, fun i hi ↦ ?_⟩
  · unfold NoWrap
    rw [hF t]
    by_cases h0 : (y.chunk t).2 = 0
    · rw [h0]; exact Nat.le_of_lt (off y.dst _).isLt
    · rw [show (off y.dst (24 * (y.chunk t).1)).toNat = _ from Sym.toNat_add_ofNat _ _ (by omega)]
      omega
  have hin : InRange (off y.dst (24 * (y.chunk t).1)) (24 * (y.chunk t).2) (off y.dst (24 * (y.chunk t).1) + BitVec.ofNat 64 i) := inRange_ofNat (by omega) (by omega)
  have h0 : 0 < (y.chunk t).2 := by omega
  have hk := ChunksView.chunk_fst_lt_pow hnw h0
  have e : (off y.dst (24 * (y.chunk t).1) + BitVec.ofNat 64 i - y.dst).toNat - 24 * (y.chunk t).1 = i := by
    rw [show off y.dst (24 * (y.chunk t).1) = y.dst + BitVec.ofNat 64 (24 * (y.chunk t).1) from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel_left]
  rw [key _ ((ChunksView.inRange_chunk_iff hnw).mp hin), ChunksView.byte, e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

end

/-! ## `drain_into_slots` -/

section
variable [Host] {C : SiteC} {rt : Runtime} {S Sd : Nat} {σ0 σ : RtState} {pool wp cell F : BitVec 64} {sc : Scratches} {mE : MachineData} {l : Nat → BitVec 64 × Nat} {s : MachineData}
  {stop : MachineState → Prop} {i : Fin 6} {P : DataMem → Prop} {inputs W : BitVec 64 → Prop} {y : SlotView} {tasks : Nat} {val : Nat → List E} {out : Nat → DataMem → DataMem}
  {outs : Nat → List (BitVec 64 × Nat)} {Q : Nat → DataMem → Prop}

omit [Host] in
/-- The job's invariant speaks of the job's bytes alone. -/
theorem slots_good [Kraken.Labels] {d d' : DataMem} (h : y.Good P inputs W d) (hs : ∀ q, y.Bytes inputs W q → d'.get? q = d.get? q) : y.Good P inputs W d' := by
  obtain ⟨⟨hw, hdm, hnw, hst, ht1, ht2, hn1, hn2⟩, hro, hrd, hap⟩ := h
  refine ⟨⟨fun w hw' ↦ ?_, fun i hi ↦ ?_, hnw, hst, ?_, ht2, hn1, hn2⟩, fun t ht ↦ ?_, fun d'' hd'' ↦ ?_, hap⟩
  · obtain ⟨h1, h2, h3⟩ := hw w hw'
    exact ⟨h1.of_agree fun i hi ↦ hs _ (.inr (.inl (.inl ⟨w, hw', inRange_ofNat hi (by decide)⟩))), h2, h3⟩
  · rw [hs _ (.inl (inRange_ofNat hi (by omega)))]
    exact hdm i hi
  · have hb : ∀ i < 16, d'.get? (addrOf tlsIndex + BitVec.ofNat 64 i) = d.get? (addrOf tlsIndex + BitVec.ofNat 64 i) := fun i hi ↦ hs _ (.inr (.inl (.inr (.inl (inRange_ofNat hi (by decide))))))
    refine ⟨fun i hi ↦ by rw [hb i hi]; exact ht1.1 i hi, ht1.2.1, ht1.2.2.of_agree fun i hi ↦ ?_⟩
    have := hb (8 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · obtain ⟨h1, h2, h3⟩ := hro t ht
    refine ⟨fun i hi ↦ ?_, h2, h3⟩
    rw [hs _ (.inr (.inl (.inr (.inr (.inl ⟨_, List.mem_map_of_mem ht, inRange_ofNat hi (by unfold NoWrap at h2; omega)⟩)))))]
    exact h1 i hi
  · exact hrd d'' fun p hp ↦ (hd'' p hp).trans (hs p (.inr (.inl (.inr (.inr (.inr hp))))))

/-- **A `drain_into_slots` job at a site.** -/
theorem slots_job (hd : DrainSpecMachine rt Sd cell sc.off) (hrun : SlotRunIn rt Sd cell i y (addrOf C.vt) tasks P inputs val out outs W) (hok : OutsOk y tasks W val out outs Q)
    (hsp : OutsSplit tasks outs) (hgood : y.Good P inputs W s.dmem) (hhu : HoleUnmapped s.dmem) (hnw : ∀ w < y.T, NoWrap (sc.tbs w + addrOf workerIdDtpoffLabel) 8)
    (hT : 0 < y.T) (h0 : 0 < tasks) (h62 : tasks < 2 ^ 62) (hdata : y.data = F + BitVec.ofNat 64 C.env)
    (hentry : VtableSlotAt mE.dmem (addrOf C.vt) vtableCall (Kraken.label! (trampoline i))) (htk : tasks = (C.tkVal s F).toNat)
    (hby : ∀ q, y.Bytes inputs W q → JobByte C σ0 y.T pool wp cell sc mE F Sd l σ s q) (hwr : ∀ q, y.Slots q ∨ W q → ¬ scratchRet mE S q ∧ ¬ ReadOnly cell C.vt q) :
    JobTo C rt S σ0 y.T pool wp cell sc mE F Sd l σ ⟨y.data, addrOf C.vt, tasks, Kraken.label! (trampoline i)⟩ (y.Bytes inputs W) (fun _ ↦ y.Rd inputs) (fun _ q ↦ y.Slots q ∨ W q)
      (Ran Sd y.T σ l wp sc (slotJobEff y val out) tasks) (fun q ↦ y.Slots q ∨ W q) stop s where
  data := hdata
  vtable := rfl
  entry := hentry
  tasks := htk
  small := h62
  byte := hby
  reads := fun _ _ _ h ↦ .inl (.inr (.inl h))
  writes := fun _ q _ h ↦ ⟨h.imp_right .inr, h⟩
  wr := fun q hq ↦ ⟨(hwr q hq).1, (hby q (hq.imp_right .inr)).pool, (hwr q hq).2⟩
  run := fun {o m slot out' J₀ I} hA hm hmap hJ ↦ by
    have hst := hgood.1.2.2.2.1
    have hk := hgood.1.2.2.1
    refine (SlotRunIn.dispatch hd hA hrun hok hsp (slots_good hgood hm) (fun stk mem ↦ jobPlace_of (hJ stk mem) hT h0) (fun q hq ↦ ?_) hnw).mono
      fun st hx ↦ hx.imp_right fun ⟨a, b, w, ⟨σ', l', hE⟩, hw⟩ ↦ ⟨a, b, w, ⟨σ', l', jobEnd_of hE fun cs ht q hq ↦ ?_⟩, hw, hE.ids wp ?_⟩
    · rw [← Option.not_isSome, hmap q, Option.not_isSome]
      exact hhu q hq
    · have hof := ht.claimOf
      cases cs with
      | nil => rfl
      | cons k ks =>
        refine runClaims_off (W := slotOutW y outs) (fun c d q h ↦ slotJobEff_same (k_lt hst hk (hof k List.mem_cons_self).2.2) hok.loc c d h) _ _ fun c hc h ↦ hq (h.imp (SlotView.slotB_in hst (hof c hc).2.2) ?_)
        rintro ⟨i, -, h2, h3⟩
        exact hok.inW i (by have := (hof c hc).2.1; exact Nat.lt_of_lt_of_le h2 this) q h3
    · exact hA.there.array.1

/-- **What a `drain_into_slots` job leaves at a site's end**: the memory of its claims' effects, one after the other, on the job's bytes. -/
theorem slots_ran {k : Nat} {σ1 : RtState} {l1 : Nat → BitVec 64 × Nat} {st : MachineState}
    (hE : SiteTo C k rt y.T pool wp cell sc F Sd l σ (y.Bytes inputs W) (Ran Sd y.T σ l wp sc (slotJobEff y val out) tasks) (fun q ↦ y.Slots q ∨ W q) s σ1 l1 st) :
    ∃ cs d, Tiles y.T 0 tasks cs ∧ (∀ q, y.Bytes inputs W q → d.get? q = s.dmem.get? q) ∧ ∀ q, y.Bytes inputs W q → st.data.dmem.get? q = (runClaims (slotJobEff y val out) cs d).get? q := by
  obtain ⟨m, d, ⟨cs, hc, hv⟩, h1, hh, hj, -⟩ := hE.ends
  exact ⟨cs, m.dmem, hc, h1, fun q hq ↦ (hj q hq).trans (hv q (hh q hq))⟩

end

end

#guard_axioms slots_job
#guard_axioms slots_ran

#guard_axioms chunks_job
#guard_axioms chunks_ran

end ProverAsm.Bus.X64.Products.Kit
