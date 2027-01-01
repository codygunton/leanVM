module

public import ProverAsm.Bus.X64.Table.Jobs.EvalsTurn
import ProverAsm.Heavy

/-!
# The job of the tables' claims: its contract, proved

`evals_claims`: a claim's run in its ghost memory (`claim_run` in the run `claimCfg`) is its confined walk in the machine (`ghost_alloc`). At the return of an
allocation that failed, the walk goes on by the code alone to the named exit (`FailAt.lift`), so the claim stops there (`ClaimNull`). The number of segment ends is one
for all entry memories, since the machine has finitely many states (`state_bdd`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym

public section

/-- **A confined run from the other memory.** -/
theorem eventually_ghost {exe : Executable} {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem} {P : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1Acc Rd₀ Wr₀ exe) P s) : ∀ d₂, MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ s.data.dmem d₂ → Eventually (step1Acc Rd Wr exe)
      (fun st ↦ ∃ d₁, MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ d₁ st.data.dmem ∧ P ⟨{ st.data with dmem := d₁ }, st.pc⟩) ⟨{ s.data with dmem := d₂ }, s.pc⟩ := by
  induction h with
  | done s hq => exact fun d₂ hf ↦ .done _ ⟨s.data.dmem, hf, hq⟩
  | step s mid hs _ ih => exact fun d₂ hf ↦ .step _ _ (step1Acc_ghost hf hs) fun s' ⟨d₁, hf', hm⟩ ↦ ih _ hm s'.data.dmem hf'

variable [Host] {rt : Runtime} {S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {m : MachineData}

/-- **The stop after a failed call**, in the machine: from a state that the ghost run's state at the failed call's return stands for, the code alone runs to the
call's exit, within the claim's bytes. `hx`: the exit reads the program counter and the registers. -/
theorem FailAt.lift {calls : List LibSite} {s : LibSite} (hs : s ∈ calls) {g st : MachineState} {bs : List (BitVec 64 × Nat)}
    (hsim : Sim S tb R W (fun _ ↦ False) m g st (bs ++ [])) (h : FailAt (claimCfg rt S tb R W m) s g)
    (hx : ∀ (st : MachineState) (d : DataMem), s.exit ⟨{ st.data with dmem := d }, st.pc⟩ → s.exit st) :
    Eventually (RunStepIn Host.exe rt.loose (AllocRd S (fun q ↦ R q ∨ InWords [] q) W m bs) (AllocWr S W m bs)) (ClaimNull calls) st := by
  obtain ⟨gd, gpc⟩ := g
  obtain ⟨sd, spc⟩ := st
  have hd := hsim.data
  have hp := hsim.pc
  dsimp only at hd hp
  subst hp
  generalize sd.dmem = d at hd
  subst hd
  have hrun := eventually_ghost h.run d hsim.pair
  have := ClaimNull.of_run (st := ⟨{ gd with dmem := d }, spc⟩) hs h.pc h.fails (hrun.monoR fun st ⟨_, _, h⟩ ↦ hx st _ h)
  exact Eventually.of_imp (fun _ _ h ↦ .inl (step1Acc_iff.mp h)) this

/-- **The end of a walk goes on** to a stop or to another end. -/
theorem AllocGo.ends {stop : MachineState → Prop} {End End' : List (BitVec 64 × Nat) → MachineState → Prop}
    (hE : ∀ bs st, End bs st → Eventually (RunStepIn Host.exe rt.loose (AllocRd S R W m bs) (AllocWr S W m bs)) (fun st1 ↦ stop st1 ∨
      Ran S W m bs st.data.dmem st1.data.dmem ∧ End' bs st1) st) : ∀ (k : Nat) (bs : List (BitVec 64 × Nat)) (st : MachineState),
    AllocGo rt S tb R W m (fun _ _ ↦ True) stop End k bs st → AllocGo rt S tb R W m (fun _ _ ↦ True) stop End' k bs st
  | 0, bs, st, h => by
    rw [AllocGo] at *
    refine Eventually.bindR h fun st1 h1 ↦ ?_
    rcases h1 with h1 | ⟨hr, h1⟩
    · exact .done _ (.inl h1)
    · exact (hE bs st1 h1).monoR fun _ h2 ↦ h2.imp_right fun h2 ↦ ⟨hr.trans h2.1, h2.2⟩
  | k + 1, bs, st, h => by
    rw [AllocGo] at *
    exact Eventually.monoR h fun st1 h1 ↦ h1.imp_right (And.imp_right fun h2 ↦ h2.mono fun bs' st' h3 ↦ ⟨trivial, AllocGo.ends hE k bs' st' h3.2⟩)

end

end ProverAsm.Runtime

namespace ProverAsm.Bus.X64.Table

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Commit.MleEvalPar
open ProverX64V3Clmul.Mle.MleEval.Task (mleSites mleSites_exit)
open ProverAsm.Bus.X64.Table.Evals

public section

/-- The job's memory is read on the objects' bytes only. -/
theorem EvalsJob.In.agree [Kraken.Labels] {y : EvalsJob} {d d' : DataMem} (h : y.In d) (hnw : ∀ r ∈ y.objs, NoWrap r.1 r.2)
    (hd : ∀ q, InRegions y.objs q → d'.get? q = d.get? q) : y.In d' := by
  have at' : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ y.objs → ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) := fun {a n} hr i hi ↦
    hd _ ⟨_, hr, inRange_ofNat hi (by have := hnw _ hr; unfold NoWrap at this; simp only at this; omega)⟩
  refine ⟨fun x hx i hi ↦ (h.words x hx i hi).of_agree fun j hj ↦ ?_, fun c hc ↦ ⟨(h.cols c hc).1, bytesAt_agree (h.cols c hc).2 fun i hi ↦ ?_⟩, h.colLen,
    ⟨h.point.1, bytesAt_agree h.point.2 fun i hi ↦ ?_⟩, h.pointLen, fun t ht ↦ ⟨bytesAt_agree (h.const t ht).1 fun i hi ↦ ?_, (h.const t ht).2⟩, h.outEnd⟩
  · rw [show off x.1 (8 * i) + BitVec.ofNat 64 j = x.1 + BitVec.ofNat 64 (8 * i + j) from ProverX64V3Clmul.Mle.FillDbl.addr_ofNat_add ..]
    exact at' (chain_mem hx) _ (by omega)
  · rw [length_flatMap_K] at hi
    refine at' (n := 8 * y.cols[c].length) (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(y.cols[c], c), ?_, rfl⟩)))) i hi
    rw [List.mk_mem_zipIdx_iff_getElem?]
    exact List.getElem?_eq_getElem hc
  · rw [length_flatMap_E] at hi
    exact at' (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)) i hi
  · exact at' (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)) i hi

variable [Host] {k km kp kl kf kd : Nat}

/-- **A claim's walk**, from one entry memory. -/
theorem evals_go (hp : NativeRustcX64.Placed ProverX64V3Clmul.Bus.Closure0Closure0Closure02.code k) (hpe : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearMleEval.code km)
    (hpp : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp) (hpl : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf) (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    {y : EvalsJob} {rt : Runtime} {S S' T : Nat} {job : Job} {cell tb : BitVec 64} {J : BitVec 64 → Prop} {e : DataMem} {stp : MachineState → Prop}
    (hst : ∀ st, ClaimNull (evalsCalls km kp) st → stp st) (hE : Entered rt k job y.data y.cols.length (evalsFrame + mleFrame) S S') (hi : y.In e)
    (hpl' : Places T job.tasks J y.objs (fun _ _ ↦ False) y.own) (hgc : GotClear J) {c : Claim} (hc : ClaimOf T job.tasks c) {m : MachineData}
    (hpre : ClaimPre S job cell (fun _ ↦ True) J (fun _ _ ↦ True) c m) (hgs : GotSeen m S) (hJm : ∀ q, J q → (m.dmem.get? q).isSome) (hhu : HoleUnmapped m.dmem)
    (ho : ∀ q, InRegions y.objs q ∨ y.own c q → m.dmem.get? q = e.get? q) :
    ∃ n, AllocGo rt S tb (RdNum False tb (InRegions y.objs)) (y.own c) m (fun _ _ ↦ True) stp (fun bs st ↦ SlotEnd Slots.none y.Q c m bs st) n [] ⟨m, job.entry⟩ := by
  obtain ⟨p1, p2, p3, p4, p5, p6, -, -, -, p10⟩ := hpre
  set R := RdNum False tb (InRegions y.objs) with hR
  have hRi : ∀ q, R q → InRegions y.objs q := fun q h ↦ h.resolve_right fun h ↦ h.1
  have own := fun q hq ↦ hpl'.own c hc q hq
  -- The claim's bytes are data memory, so off the hole.
  have gmap : ∀ l ∈ runtimeSyms, Mapped m.dmem (gotAddr l) 8 := fun l hl ↦ (hgs.1 l hl).1.1
  have hb : ∀ q, GBase S R (y.own c) (fun _ ↦ False) m q → (m.dmem.get? q).isSome := fun q hq ↦ by
    rcases hq with (hq | hq | hq | ⟨l, hl, -, hq⟩ | ⟨_, h, -⟩) | ⟨l, hl, hq⟩ | hq
    · exact hJm q (hpl'.read q (hRi q hq))
    · exact hJm q (own q hq).1
    · exact mapped_of_scratchRet p4 hq
    · exact (gmap l hl).isSome_of_inRange hq
    · cases h
    · exact (gmap l hl).isSome_of_inRange hq
    · exact hq.elim
  have hh : ∀ q, GBase S R (y.own c) (fun _ ↦ False) m q → ¬ InHole q := fun q hq hh ↦ by
    have := hb q hq
    rw [Option.isNone_iff_eq_none.mp (hhu q hh)] at this
    cases this
  obtain ⟨g, σ, hsim, hrt, hlive, hg⟩ := ghost_start (rt := rt) (S := S) (tb := tb) (R := R) (W := y.own c) (X := fun _ ↦ False) (m := m) (H := []) (st := ⟨m, job.entry⟩)
    hb hh hgs.1 hgc.1 (fun _ h ↦ (nomatch h)) .nil (fun _ ⟨_, h, _⟩ ↦ (nomatch h)) fun _ h ↦ (nomatch h)
  have hgi : GInv S tb R (y.own c) (fun _ ↦ False) m σ g := hrt.1
  have base : ∀ q, GBase S R (y.own c) (fun _ ↦ False) m q → g.get? q = m.dmem.get? q := fun q hq ↦ hg q (.inl hq)
  have bO : ∀ {q}, InRegions y.objs q → GBase S R (y.own c) (fun _ ↦ False) m q := fun h ↦ .inl (.inl (.inl h))
  have bW : ∀ {q}, y.own c q → GBase S R (y.own c) (fun _ ↦ False) m q := fun h ↦ .inl (.inr (.inl h))
  have bS : ∀ {q}, scratchRet m S q → GBase S R (y.own c) (fun _ ↦ False) m q := fun h ↦ .inl (.inr (.inr (.inl h)))
  have bmap : ∀ {q}, GBase S R (y.own c) (fun _ ↦ False) m q → (g.get? q).isSome := fun h ↦ by rw [base _ h]; exact hb _ h
  have bown : ∀ {q}, GBase S R (y.own c) (fun _ ↦ False) m q → ¬ σ.own q := fun h ho ↦ ((hgi.own _).mp ho).1 h
  have hm1 : ClaimIn (claimCfg rt S tb R (y.own c) m) (ghostRt rt S tb R (y.own c) (fun _ ↦ False) m) y S S' σ c { m with dmem := g } := {
    rt := ⟨⟨p4.1, p4.2.1, fun i hi ↦ bmap (bS (inRange_ofNat hi (by have := p4.1; have := p4.2.1; omega)))⟩, hrt.1, hrt.2.1, fun q hq ↦ bown (bS hq), hrt.2.2,
      fun l hl i hi hq ↦ got_ne (hgs.2 _ hq) hl hi rfl⟩
    rdi := p1.trans hE.data
    rsi := p2
    rdx := p3
    align := p5
    df := p10
    lt := hc.1
    le := by have := hc.2.1; rw [hE.count] at this; exact this
    room := hE.room
    mem := hi.agree hpl'.noWrap fun q hq ↦ (base q (bO hq)).trans (ho q (.inl hq))
    noWrap := hpl'.noWrap
    objs := fun q hq ↦ ⟨bmap (bO hq), fun hs ↦ p6 q hs (hpl'.read q hq), bown (bO hq), hgc.2 q (hpl'.read q hq)⟩
    out := fun q hq ↦ ⟨bmap (bW hq), fun hs ↦ p6 q hs (own q hq).1, bown (bW hq), hgc.2 q (own q hq).1, (own q hq).2.2.1⟩
    stk := fun _ h ↦ h
    rd := fun _ _ hq ↦ .inl (.inl (.inl hq))
    wr := fun _ q hq ↦ ⟨.inl (.inr (.inl hq)), hh q (bW hq), .inl hq⟩ }
  have hrun := claim_run (heap_claim hE.budget hh) hp hpe hpp hpl hpf hpd hm1
  rw [← hE.entry] at hrun
  obtain ⟨n, hn⟩ := ghost_alloc (stop := stp) hrun [] ⟨m, job.entry⟩ hsim
  have eR : (fun q ↦ R q ∨ InWords [] q) = R := funext fun q ↦ propext ⟨fun h ↦ h.resolve_right fun ⟨_, h, _⟩ ↦ (nomatch h), .inl⟩
  rw [eR] at hn
  refine ⟨n, AllocGo.ends (fun bs st ⟨g', hs, hq⟩ ↦ ?_) n [] _ hn⟩
  rcases hq with ⟨q1, q2, q3, q4, ⟨σ', F, hl'⟩, q5⟩ | ⟨s, hs', hf⟩
  · have hr : ∀ r, st.data.regs.get64 r = g'.data.regs.get64 r := fun r ↦ by rw [hs.data]
    obtain ⟨σ1, hi1, hla1, hp1⟩ := hs.own
    have hbs : bs = [] := by
      have := hp1.symm.trans (GInv.live_perm hi1 F.rtAt.1 hla1 F.rtAt.2.1)
      rw [hl', hlive, List.append_nil] at this
      exact this.eq_nil
    subst hbs
    have hret : retOf { m with dmem := g } = retOf m := ProverX64V3Clmul.Runtime.retOf_congr rfl fun j hj ↦ base _ (bS (by
      have h1 := p4.1
      have h2 := p4.2.1
      rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff h1 h2, Sym.toNat_add_ofNat _ _ (by omega)]
      omega))
    refine .done _ (.inr ⟨.refl _, hs.pc.trans (q1.trans hret), (hr .rsp).trans q2, fun r hr' ↦ (hr r).trans (q3 r hr'), by rw [hs.data]; exact q4, ?_, fun _ h ↦ (nomatch h)⟩)
    rw [Slots.done_none]
    refine ⟨rfl, fun t ht ↦ ?_⟩
    obtain ⟨t1, t2⟩ := mem_tasksOf.1 ht
    refine bytesAt_agree (q5 t t1 (by omega)) fun i hi ↦ hs.rd _ (.inr (.inl ⟨t, ht, inRange_ofNat ?_ (by decide)⟩))
    rwa [toBytes_length] at hi
  · have := FailAt.lift (calls := evalsCalls km kp) hs' hs hf fun st d h ↦ by
      have hx := mleSites_exit hs' h
      have e : ∀ {s : LibSite}, s ∈ mleSites km kp → ∀ {st}, VecExit st → s.exit st := fun {s} hs {st} h ↦ by
        simp only [mleSites, ProverX64V3Clmul.Mle.PackedEq.packedSites, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl <;> exact h
      exact e hs' hx
    rw [eR] at this
    exact this.monoR fun st h ↦ .inl (hst st h)

/-- **The job of the tables' claims meets its contract.** -/
theorem evals_claims : EvalsClaims k km kp kl kf kd := by
  intro hp hpe hpp hpl hpf hpd y rt S S' T tbs job cell J e stp hst hE hi hpl' hgc
  have one : ∀ c, ∃ K, ∀ m : MachineData, (ClaimOf T job.tasks c ∧ ClaimPre S job cell (fun _ ↦ True) J (fun _ _ ↦ True) c m ∧ GotSeen m S ∧
      (∀ q, J q → (m.dmem.get? q).isSome) ∧ HoleUnmapped m.dmem ∧ ∀ q, InRegions y.objs q ∨ y.own c q → m.dmem.get? q = e.get? q) →
      AllocGo rt S (tbs c.worker) (RdNum False (tbs c.worker) (InRegions y.objs)) (y.own c) m (fun _ _ ↦ True) stp (fun bs st ↦ SlotEnd Slots.none y.Q c m bs st) K []
        ⟨m, job.entry⟩ := fun c ↦ by
    have hb : Bdd MachineData := state_bdd.surj (·.data) fun d ↦ ⟨⟨d, 0⟩, rfl⟩
    refine hb (fun m n ↦ _ → AllocGo rt S (tbs c.worker) (RdNum False (tbs c.worker) (InRegions y.objs)) (y.own c) m (fun _ _ ↦ True) stp
      (fun bs st ↦ SlotEnd Slots.none y.Q c m bs st) n [] ⟨m, job.entry⟩) (fun m n j h h' ↦ .more (fun bs st d' he hd ↦ ?_) j n _ _ (h h')) fun m ↦ ?_
    · obtain ⟨e1, e2, e3, e4, e5, -⟩ := he
      refine ⟨e1, e2, e3, e4, ?_, fun _ h ↦ (nomatch h)⟩
      rw [Slots.done_none] at e5 ⊢
      refine ⟨e5.1, fun t ht ↦ bytesAt_agree (e5.2 t ht) fun i hi ↦ hd _ (.inr (.inl ⟨t, ht, inRange_ofNat ?_ (by decide)⟩))⟩
      rwa [toBytes_length] at hi
    · by_cases h' : ClaimOf T job.tasks c ∧ ClaimPre S job cell (fun _ ↦ True) J (fun _ _ ↦ True) c m ∧ GotSeen m S ∧
        (∀ q, J q → (m.dmem.get? q).isSome) ∧ HoleUnmapped m.dmem ∧ ∀ q, InRegions y.objs q ∨ y.own c q → m.dmem.get? q = e.get? q
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := id h'
        exact (evals_go hp hpe hpp hpl hpf hpd hst hE hi hpl' hgc h1 h2 h3 h4 h5 h6).imp fun _ h _ ↦ h
      · exact ⟨0, fun h ↦ absurd h h'⟩
  choose N hN using one
  refine ⟨N, fun c hc m ks h1 h2 _ h4 h5 h6 _ _ ↦ ?_⟩
  rw [Slots.wr_none]
  exact AllocGo.mono (fun _ _ _ ↦ ⟨fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h)⟩) (fun _ _ h ↦ h) _ _ _ (hN c m ⟨hc, h1, h2, h4, h5, fun q hq ↦ h6 q ⟨hq, id⟩⟩)

#guard_axioms evals_claims

end

end ProverAsm.Bus.X64.Table
