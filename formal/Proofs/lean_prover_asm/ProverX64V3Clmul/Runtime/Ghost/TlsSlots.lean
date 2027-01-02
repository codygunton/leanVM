module

public import ProverAsm.Runtime.ClaimAlloc
public import ProverX64V3Clmul.Runtime.Ghost.Run
import ProverAsm.Runtime.LibcWitness.Steps
import ProverAsm.Heavy

/-!
# A claim that calls `__tls_get_addr` alone is one whose slot has no block (x86-64)

Two contracts speak of a claim that uses its worker's slot. `ClaimRunTls` is for claims that call no function of the runtime but `__tls_get_addr`; `ClaimRunSlots` is for claims that also allocate, and a
dispatch where the calling thread may run the job itself takes that one.

- `FoldsOwn.use`: the claims of a `FoldsOwn` share nothing but their worker's slot (`SlotUse`), the slots being `effSlots`;
- `TlsGo.alloc`: the walk of the first contract is one of the second. After a call the first goes on from a memory with all of the job's bytes mapped, of which the second knows the claim's own only; so the walk
  runs on such a memory, and the machine's has the same bytes of the claim's (`segment_on`);
- `ClaimRunTls.slots`: the contract.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- What claim `c` leaves of its own bytes, from the memory `e0` at the dispatch's start. -/
def OwnAs (P : Claim → BitVec 64 → Prop) (eff : Claim → DataMem → DataMem) (e0 : DataMem) (c : Claim) (d : DataMem) : Prop := ∀ q, P c q → d.get? q = (eff c e0).get? q

end

public section

variable {T n : Nat} {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {V : Nat → BitVec 64 → Prop} {P R : Claim → BitVec 64 → Prop} {e e0 : DataMem}

/-- **The claims share nothing but their worker's slot.** -/
theorem FoldsOwn.use (F : FoldsOwn T n Inv J eff V P R) (he : ∀ q, J q → e.get? q = e0.get? q) : SlotUse T n J (effSlots V eff e0) R (ownW V P) (fun c _ ↦ OwnAs P eff e0 c) e where
  apart c c' hc hc' hra q hw h := by
    rcases hw with hw | hw <;> rcases h with (h | h) | h
    · exact ⟨F.apart _ _ q hw h, hw⟩
    · exact absurd hw (F.ownSlot c' _ q h)
    · exact absurd hw (F.reads c' _ q hc' h)
    · exact absurd h (F.ownSlot c _ q hw)
    · exact absurd h (F.own c c' q hc hc' hra hw)
    · exact absurd hw (F.ownReads c c' q hc' h)
  mine c _ q _ _ h h' := h.elim (fun h ↦ F.apart _ _ q h h') fun h ↦ absurd h' (F.ownSlot c _ q h)
  sub _ _ _ h := .inl h
  slot w q hw hq := F.slots w hw q hq
  frame c _ _ _ _ h hag q hq := (hag q (.inl ⟨.inr (.inr hq), F.ownSlot c _ q hq⟩)).trans (h q hq)
  blocks _ _ _ _ := rfl
  keep _ _ _ _ h hag q hq := (hag q (.inl hq)).trans (h q hq)
  init w hw := ⟨rfl, fun q hq ↦ he q (F.slots w hw q hq)⟩

/-- A memory with the bytes `A` of `d` and the others of `g`. -/
theorem splice_ex (A : BitVec 64 → Prop) (d g : DataMem) : ∃ d' : DataMem, (∀ q, A q → d'.get? q = d.get? q) ∧ ∀ q, ¬A q → d'.get? q = g.get? q := by
  classical
  refine ⟨splice A d g, fun q h ↦ ?_, fun q h ↦ ?_⟩ <;> unfold splice
  · simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_filter', h, decide_true, Bool.not_true]
    cases d[q]? <;> cases g[q]? <;> rfl
  · simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_filter', h, decide_false, Bool.not_false]
    cases d[q]? <;> cases g[q]? <;> rfl

section
variable [Host] {rt : Runtime} {S : Nat} {tb : BitVec 64} {Rc Wc : BitVec 64 → Prop} {m : MachineData} {End : MachineState → Prop} {stop : MachineState → Prop} {Mid : List (BitVec 64 × Nat) → DataMem → Prop}

omit [Host] in
theorem mine_rd [Kraken.Labels] {q : BitVec 64} (h : Mine S tb Rc Wc m q) : AllocRd S (RdNum True tb Rc) Wc m [] q := by
  rcases h with h | h | h | h
  · exact .inl (.inl h)
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inl (.inr ⟨trivial, h⟩)

/-- **The walk of a claim that calls `__tls_get_addr` alone**, on the machine's memory, which has the claim's own bytes of the walk's memory `g`. -/
theorem TlsGo.alloc (hMid : ∀ d, Mid [] d) : ∀ (k : Nat) (st : MachineState) (g : DataMem), TlsGo rt S tb Rc Wc J m (fun _ ↦ False) End k ⟨{ st.data with dmem := g }, st.pc⟩ →
    (∀ q, Mine S tb Rc Wc m q → st.data.dmem.get? q = g.get? q) → (∀ q, J q → (g.get? q).isSome) →
    AllocGo rt S tb (RdNum True tb Rc) Wc m Mid stop (fun bs s ↦ bs = [] ∧ ∃ g', End ⟨{ s.data with dmem := g' }, s.pc⟩ ∧ ∀ q, Mine S tb Rc Wc m q → s.data.dmem.get? q = g'.get? q) k [] st := by
  have wm : ∀ q, Wc q ∨ scratchRet m S q → Mine S tb Rc Wc m q := fun q h ↦ .inr (h.elim .inl fun h ↦ .inr (.inl h))
  -- A segment on the walk's memory is one on the machine's.
  have seg : ∀ {st : MachineState} {g : DataMem} {Q : MachineState → Prop}, Eventually (RunStepIn Host.exe rt.loose (Mine S tb Rc Wc m) (fun q ↦ Wc q ∨ scratchRet m S q))
        (fun st1 ↦ False ∨ Stretch S Wc m g st1.data.dmem ∧ Q st1) ⟨{ st.data with dmem := g }, st.pc⟩ → (∀ q, Mine S tb Rc Wc m q → st.data.dmem.get? q = g.get? q) →
      Eventually (RunStepIn Host.exe rt.loose (AllocRd S (RdNum True tb Rc) Wc m []) (AllocWr S Wc m [])) (fun st1 ↦ Ran S Wc m [] st.data.dmem st1.data.dmem ∧
        ∃ g', Kept g g' ∧ Q ⟨{ st1.data with dmem := g' }, st1.pc⟩ ∧ ∀ q, Mine S tb Rc Wc m q → st1.data.dmem.get? q = g'.get? q) st := fun {st g Q} h hag ↦ by
    refine ((segment_on h hag fun q hq hs ↦ by rw [hag q (wm q hq)]; exact hs).of_imp fun _ _ h ↦ runStepIn_mono (fun _ ↦ mine_rd) (fun q hq ↦ hq.elim .inl fun h ↦ .inr (.inl h)) h).monoR fun st1 h1 ↦ ?_
    obtain ⟨g', h1, h2, h3, -⟩ := h1
    obtain ⟨⟨s1, s2⟩, h1⟩ := h1.resolve_left id
    refine ⟨⟨fun q hq ↦ (h3 q fun h ↦ hq (h.elim .inl fun h ↦ .inr (.inl h))).2, fun q hq ↦ ?_⟩, g', s2, h1, h2⟩
    by_cases hw : Wc q ∨ scratchRet m S q
    · rw [h2 q (wm q hw)]
      exact s2 q (by rwa [← hag q (wm q hw)])
    · rw [(h3 q hw).2]; exact hq
  intro k
  induction k with
  | zero =>
    intro st g h hag _
    rw [TlsGo] at h
    rw [AllocGo]
    exact (seg h hag).monoR fun st1 ⟨h1, g', _, h3, h4⟩ ↦ .inr ⟨h1, rfl, g', h3, h4⟩
  | succ k ih =>
    intro st g h hag hJ
    rw [TlsGo] at h
    rw [AllocGo]
    refine (seg h hag).monoR fun st1 ⟨h1, g1, hk, ⟨S', T, hnext⟩, h4⟩ ↦ .inr ⟨h1, ?_⟩
    have hsub := T.sub
    have hstk : ∀ i < S' + 8, st1.data.dmem.get? (rspOf st1.data - BitVec.ofNat 64 S' + BitVec.ofNat 64 i) = g1.get? (rspOf st1.data - BitVec.ofNat 64 S' + BitVec.ofNat 64 i) := fun i hi ↦ by
      obtain ⟨a1, a2, -⟩ := T.stack
      have a1 : S' ≤ (rspOf st1.data).toNat := a1
      have a2 : (rspOf st1.data).toNat + 8 ≤ 2 ^ 64 := a2
      exact h4 _ (.inr (.inr (.inl (hsub _ (inRange_ofNat hi (by omega))))))
    have hra : ∀ q, InRange (rspOf st1.data) 8 q → st1.data.dmem.get? q = g1.get? q := fun q hq ↦ by
      have e : rspOf st1.data - BitVec.ofNat 64 S' + BitVec.ofNat 64 (S' + (q - rspOf st1.data).toNat) = q := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have := hstk (S' + (q - rspOf st1.data).toNat) (by have : (q - rspOf st1.data).toNat < 8 := hq; omega)
      rwa [e] at this
    have hidx : ∀ q, InRange (reg st1.data .rdi) 16 q → st1.data.dmem.get? q = g1.get? q := fun q hq ↦ h4 q (.inl (T.idx q hq))
    refine .tls (S' := S') ⟨T.budget, ⟨T.stack.1, T.stack.2.1, fun i hi ↦ by rw [hstk i hi]; exact T.stack.2.2 i hi⟩, hsub, T.df⟩ T.pc (fun q hq ↦ .inl (T.idx q hq)) T.noWrap fun st' hb hax ↦ ⟨hMid _, ?_⟩
    obtain ⟨d', d1, d2⟩ := splice_ex (Mine S tb Rc Wc m) st'.data.dmem g1
    refine ih st' d' (hnext st' d' ⟨?_, hb.rsp, hb.regs, ?_, hb.df, fun q hq hs ↦ ?_, fun q hq hs ↦ ?_⟩ d1 fun q hq ↦ ?_) (fun q hq ↦ (d1 q hq).symm) fun q hq ↦ ?_
    · exact hb.pc.trans (LibcWitness.retOf_congr rfl fun q hq ↦ (hra q hq))
    · refine hax.trans ?_
      rw [wordOf_congr fun i hi ↦ ?_]
      have := hidx (reg st1.data .rdi + BitVec.ofNat 64 (8 + i)) (inRange_ofNat (by omega) (by decide))
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
    · exact (hb.mem q (mine_rd hq) hs id).trans (h4 q hq)
    · exact hb.mapped q (mine_rd hq) (by rw [h4 q hq]; exact hs)
    all_goals
      by_cases hM : Mine S tb Rc Wc m q
      · rw [d1 q hM]
        exact hb.mapped q (mine_rd hM) (by rw [h4 q hM]; exact hk q (hJ q hq))
      · rw [d2 q hM]
        exact hk q (hJ q hq)

end

section
variable [Host] {rt : Runtime} {S : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell : BitVec 64} {N : Claim → Nat} {stop : MachineState → Prop}

/-- **Claims that fold into their slots and call `__tls_get_addr` alone**, as claims on slots without blocks: from the memory `e`, which has the job's bytes of `e0`. -/
theorem ClaimRunTls.slots (hrun : ClaimRunTls rt S T tbs job cell Inv J eff (ownW V P) R N fun _ ↦ False) (F : FoldsOwn T job.tasks Inv J eff V P R) (hinv : Inv e0)
    (he : ∀ q, J q → e.get? q = e0.get? q) (hJ : ∀ c q, ClaimOf T job.tasks c → R c q ∨ P c q → J q) :
    ClaimRunSlots rt S T tbs True job cell J (effSlots V eff e0) R (ownW V P) (fun c _ ↦ OwnAs P eff e0 c) N stop e := by
  intro c hc m ks hp hg hn hJm _ hag hI _
  have hrd : ∀ q, R c q → m.dmem.get? q = e0.get? q := fun q hq ↦ (hag q ⟨.inl hq, F.reads c _ q hc hq⟩).trans (he q (hJ c q hc (.inl hq)))
  have hdo : ∀ q, R c q ∨ V c.worker q → m.dmem.get? q = (runClaims eff ks e0).get? q := fun q hq ↦ hq.elim (fun hq ↦ (hrd q hq).trans (F.run_reads hc hq ks _).symm) (hI q)
  have hInv : Inv m.dmem := F.inv _ (F.invs ks _ hinv) c m.dmem hc hdo hJm
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, -, -, p10⟩ := hp
  have hgo := TlsGo.alloc (stop := stop) (Mid := SlotMid (effSlots V eff e0) c.worker ((effSlots V eff e0).H c.worker m.dmem)) (fun d ↦ ⟨fun _ h ↦ h, fun _ h ↦ .inl h⟩) (N c) ⟨m, job.entry⟩ m.dmem
    (hrun c hc m ⟨p1, p2, p3, p4, p5, p6, p7, hInv, trivial, p10⟩ hg (hn trivial)) (fun _ _ ↦ rfl) hJm
  have eW : (effSlots V eff e0).Wr (ownW V P) m c = ownW V P c := by
    funext q
    exact propext ⟨fun h ↦ h.elim id fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil, .inl⟩
  rw [eW]
  refine hgo.mono (fun _ _ h ↦ h) fun bs st ⟨hbs, g', ⟨e1, e2, e3, e4, e5⟩, h2⟩ ↦ ?_
  subst hbs
  have hown : ∀ q, ownW V P c q → st.data.dmem.get? q = (eff c m.dmem).get? q := fun q hq ↦ (h2 q (.inr (.inl hq))).trans (e5 q hq)
  refine ⟨e1, e2, e3, e4, ⟨fun q hq ↦ (hown q (.inr hq)).trans (F.ownEff c _ _ hrd q hq), fun _ h ↦ .inl h, fun ks' hI' q hq ↦ ?_⟩, fun _ h ↦ h⟩
  have hdo' : ∀ q, R c q ∨ V c.worker q → m.dmem.get? q = (runClaims eff ks' e0).get? q := fun q hq ↦ hq.elim (fun hq ↦ (hrd q hq).trans (F.run_reads hc hq ks' _).symm) (hI' q)
  refine (hown q (.inl hq)).trans ((F.slotEff c _ _ hdo' q hq).trans ?_)
  rw [runClaims_append]
  rfl

end

end

#guard_axioms ClaimRunTls.slots
#guard_axioms FoldsOwn.use

end ProverAsm.Runtime
