module

public import ProverAsm.Whir.Open.Calls.DispSlots
import ProverAsm.Whir.Open.Free
import ProverAsm.Runtime.Order
import ProverAsm.Runtime.EndState
import ProverAsm.Heavy

/-!
# An inlined dispatch whose claims keep blocks (x86-64)

As `DispSlots.lean`, for a job whose claims allocate, keep the blocks of their results and may stop at a refused allocation (`map_collect`). No worker has a slot.

- `AllocGo.nodup`: the blocks that a claim holds are distinct. So its contract need not say it.
- `BlocksBody`: such a job of the body.
- `disp_blocks`: **the dispatch**. It ends at a claim's stop, or the body holds the claims' blocks too and each claim's fact is there.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym

public section

section
variable [Host] {rt : Runtime} {S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {m : MachineData}

/-- A new block is none of those that the claim holds. -/
theorem NewBlock.fresh {bs : List (BitVec 64 × Nat)} {d : DataMem} {p : BitVec 64} {n : Nat} (h : NewBlock S R W m bs d p n) : (p, n) ∉ bs := fun hb ↦
  h.off p (inRange_self h.pos) (.inr (.inr (.inr (.inr ⟨_, hb, inRange_self h.pos⟩))))

theorem AllocCall.nodup {bs : List (BitVec 64 × Nat)} {st : MachineState} {G G' : List (BitVec 64 × Nat) → MachineState → Prop} (h : AllocCall rt S tb R W m bs st G) (hn : bs.Nodup)
    (hG : ∀ bs' st', bs'.Nodup → G bs' st' → G' bs' st') : AllocCall rt S tb R W m bs st G' := by
  cases h with
  | pause h => exact .pause fun d' hd ↦ hG _ _ hn (h d' hd)
  | tls h pc idx nw k => exact .tls h pc idx nw fun st' h1 h2 ↦ hG _ _ hn (k st' h1 h2)
  | malloc h pc pos k =>
    exact .malloc h pc pos fun st' bs' h1 h2 ↦ hG _ _ (h2.elim (fun h ↦ h.2.1 ▸ hn) fun h ↦ h.2.2 ▸ List.nodup_cons.mpr ⟨h.1.fresh, hn⟩) (k st' bs' h1 h2)
  | calloc h pc pos k =>
    exact .calloc h pc pos fun st' bs' h1 ↦ hG _ _ (h1.2.elim (fun h ↦ h.2.1 ▸ hn) fun h ↦ h.2.2.2 ▸ List.nodup_cons.mpr ⟨h.1.fresh, hn⟩) (k st' bs' h1)
  | memalign h pc al pos nw out k =>
    exact .memalign h pc al pos nw out fun st' bs' h1 h2 ↦ hG _ _ (h2.elim (fun h ↦ h.2.1 ▸ hn) fun ⟨_, _, _, h3, _, h5⟩ ↦ h5 ▸ List.nodup_cons.mpr ⟨h3.fresh, hn⟩) (k st' bs' h1 h2)
  | free h pc mem arg k => exact .free h pc mem arg fun st' h1 ↦ hG _ _ (hn.erase _) (k st' h1)
  | realloc h pc mem arg pos k =>
    exact .realloc h pc mem arg pos fun st' bs' h1 ↦ hG _ _ (h1.elim (fun h ↦ h.2.2.1 ▸ hn) fun h ↦ h.2.2.2.2 ▸ List.nodup_cons.mpr ⟨h.2.1.fresh, hn.erase _⟩) (k st' bs' h1)

/-- **The blocks that a claim holds are distinct.** -/
theorem AllocGo.nodup {Mid : List (BitVec 64 × Nat) → DataMem → Prop} {stop : MachineState → Prop} {End : List (BitVec 64 × Nat) → MachineState → Prop} : ∀ (k : Nat) (bs : List (BitVec 64 × Nat)) (st : MachineState), bs.Nodup →
    AllocGo rt S tb R W m Mid stop End k bs st → AllocGo rt S tb R W m Mid stop (fun bs st ↦ End bs st ∧ bs.Nodup) k bs st
  | 0, bs, st, hn, h => by
    rw [AllocGo] at *
    exact Eventually.monoR h fun st1 h1 ↦ h1.imp_right (And.imp_right (⟨·, hn⟩))
  | k + 1, bs, st, hn, h => by
    rw [AllocGo] at *
    exact Eventually.monoR h fun st1 h1 ↦ h1.imp_right (And.imp_right fun h2 ↦ h2.nodup hn fun bs' st' hn' h3 ↦ ⟨h3.1, AllocGo.nodup k bs' st' hn' h3.2⟩)

/-- **The claims' contract, with distinct blocks.** -/
theorem ClaimRunSlots.nodup {T : Nat} {tbs : Nat → BitVec 64} {ids : Prop} {job : Job} {cell : BitVec 64} {J : BitVec 64 → Prop} {K : Slots} {R W : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop}
    {N : Claim → Nat} {stop : MachineState → Prop} {e : DataMem} (h : ClaimRunSlots rt S T tbs ids job cell J K R W Q N stop e) : ClaimRunSlots rt S T tbs ids job cell J K R W (fun c bs d ↦ Q c bs d ∧ bs.Nodup) N stop e :=
  fun c hc m ks h1 h2 h3 h4 h5 h6 h7 h8 ↦ (AllocGo.nodup _ _ _ List.nodup_nil (h c hc m ks h1 h2 h3 h4 h5 h6 h7 h8)).mono (fun _ _ h ↦ h)
    fun _ _ ⟨⟨a1, a2, a3, a4, ⟨b1, b2⟩, a6⟩, hn⟩ ↦ ⟨a1, a2, a3, a4, ⟨⟨b1, hn⟩, b2⟩, a6⟩

end

end

end ProverAsm.Runtime

namespace ProverAsm.Whir.Open

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Runtime.X64.DispSite

set_option linter.unusedSectionVars false

@[expose] public section

/-- **A job of the body whose claims keep blocks**, at the site `C`, whose frame is at `Fr`, from the state `s`. `J`: the bytes that the claims use; `ts`: the read-only data among them; `Wr`: those that the claims write. -/
structure BlocksBody [Host] (C : SiteC) (rt : Runtime) (T : Nat) (tbs : Nat → BitVec 64) (cell : BitVec 64) (m0 : MachineData) (F Sd : Nat) (own ts : List (BitVec 64 × Nat)) (job : Job) (J : BitVec 64 → Prop)
    (R W : Claim → BitVec 64 → Prop) (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (N : Claim → Nat) (stop : MachineState → Prop) (Wr : BitVec 64 → Prop) (s : MachineData) : Prop where
  data : job.data = rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 C.env
  vtable : job.vtable = addrOf C.vt
  tasks : job.tasks = (C.tkVal s (rspOf m0 - BitVec.ofNat 64 F)).toNat
  small : job.tasks < 2 ^ 62
  bytes : ∀ q, J q → (FrLow m0 F q ∧ ¬ FrW C (rspOf m0 - BitVec.ofNat 64 F) q) ∨ InRegions own q ∨ InRegions ts q
  reads : ∀ c q, ClaimOf T job.tasks c → R c q → J q
  writes : ∀ c q, ClaimOf T job.tasks c → W c q → J q ∧ Wr q
  wr : ∀ q, Wr q → InRegions own q
  run : EachCause (fun h e ↦ @ClaimRunSlots h rt Sd T tbs False job cell J Slots.none R W Q N e s.dmem) stop
  apart : ∀ c c', ClaimOf T job.tasks c → ClaimOf T job.tasks c' → RangesApart c c' → ∀ q, W c q → ¬ (W c' q ∨ R c' q)
  frame : ∀ c bs d d', ClaimOf T job.tasks c → Q c bs d → (∀ q, R c q ∨ W c q ∨ InRegions bs q → d'.get? q = d.get? q) → Q c bs d'

end

public section

/-- No worker has a slot. -/
theorem use_none {T n : Nat} {J : BitVec 64 → Prop} {R W : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop}
    (apart : ∀ c c', ClaimOf T n c → ClaimOf T n c' → RangesApart c c' → ∀ q, W c q → ¬ (W c' q ∨ R c' q))
    (frame : ∀ c bs d d', ClaimOf T n c → Q c bs d → (∀ q, R c q ∨ W c q ∨ InRegions bs q → d'.get? q = d.get? q) → Q c bs d') (e : DataMem) : SlotUse T n J Slots.none R W Q e where
  apart c c' h h' ha q hq hx := (apart c c' h h' ha q hq hx).elim
  mine _ _ _ _ _ _ h := h.elim
  sub _ _ _ h := h.elim
  slot _ _ _ h := h.elim
  frame c bs d d' hc hQ hq := frame c bs d d' hc hQ fun q hx ↦ hq q (by
    rcases hx with hx | hx | ⟨b, hb, hx⟩
    · exact .inl ⟨.inl hx, id⟩
    · exact .inl ⟨.inr hx, id⟩
    · exact .inr ⟨b, hb, List.not_mem_nil, hx⟩)
  blocks _ _ _ _ := rfl
  keep _ _ _ _ _ _ := trivial
  init _ _ := ⟨rfl, trivial⟩

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m1 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own ts : List (BitVec 64 × Nat)} {F n k : Nat} {C : SiteC} {st : MachineState} {job : Job} {J : BitVec 64 → Prop}
  {R W : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {N : Claim → Nat} {stop : MachineState → Prop} {Wr : BitVec 64 → Prop}

/-- **What the claims leave**: each has its fact, and its blocks are new ones of the runtime, all distinct. -/
def BlocksDone (T n : Nat) (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (d : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) : Prop :=
  ∃ (cs : List Claim) (gs : Claim → List (BitVec 64 × Nat)), Tiles T 0 n cs ∧ (∀ c ∈ cs, Q c (gs c) d ∧ (gs c).Nodup ∧ ∀ b ∈ gs c, NewAt σ σ2 T lines l2 b) ∧ ∀ c ∈ cs, ∀ c' ∈ cs, c ≠ c' → ∀ b ∈ gs c, b ∉ gs c'

/-- **The dispatch of a job whose claims keep blocks**, from the test of `POOL` to its end or to a claim's stop. At the end, in each state that differs from this one in `IN_TASK` only, where it is `0`, the body
holds the claims' blocks besides its own, and the claims' facts hold. -/
theorem disp_blocks (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (h : CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ' lines' own m1) (hAr : Args σ T pool wp tb cell sc blocks ps m0 n) (hC : C.Ok)
    (hp : Placed C.code k) (Ro : SiteRo S σ T pool wp tb cell sc blocks ps m0 C.vt job.entry) (hro : RoAt S σ T pool wp tb cell sc blocks ps m0 ts) (L : Lead m0 F tb m1 st.data)
    (hF48 : 48 ≤ F) (h16 : F % 16 = 8) (hS : Sd + drainFrame + 8 + F ≤ S) (hT : 2 ≤ T) (hN : C.N + 8 ≤ F) (hfw : ∀ x ∈ C.frW, x.1 + x.2 + 48 ≤ F)
    (hkn : ∀ x ∈ C.kn, reg st.data x.1 = BitVec.ofNat 64 x.2) (hbud : rt.budget ≤ Sd + drainFrame) (hd : DrainSpecMachine rt Sd cell sc.off) (hhole : HoleOff rt) (hst : StopsOk stop)
    (B : BlocksBody C rt T sc.tbs cell m0 F Sd own ts job J R W Q N stop Wr st.data) (hpc : st.pc = Host.addrOf (k + C.start)) :
    Eventually (step1 Host.exe) (fun e ↦ stop e ∨ e.pc = Host.addrOf (k + C.fin) ∧ (∀ p ∈ C.regs, reg e.data p.1 = p.2.val C.slots st.data (rspOf m0 - BitVec.ofNat 64 F) p.1) ∧
      DispatchedTo rt S σ T pool wp tb cell sc blocks ps m0 own F n C J (fun _ _ _ _ ↦ True) (Hole Sd T σ' lines' (LateFree σ' wp T sc.tbs)) Wr st.data e.data ∧
      ∃ (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (cs : List Claim) (gs : Claim → List (BitVec 64 × Nat)), Tiles T 0 job.tasks cs ∧ ∀ e' : MachineData, rspOf e' = rspOf e.data → e'.df = false → Kept e.data.dmem e'.dmem →
        (∀ q, q ≠ itAt tb → e'.dmem.get? q = e.data.dmem.get? q) → e'.dmem.get? (itAt tb) = some 0 →
          CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ2 l2 (cs.flatMap gs ++ own) e' ∧ ∀ c ∈ cs, Q c (gs c) e'.dmem) st := by
  refine (disp_ends (job := job) (J := J) (R := R) (W := W) (End := fun _ d σ2 l2 ↦ BlocksDone T job.tasks Q σ' lines' d σ2 l2) H h hAr hC hp Ro L hF48 h16 hS hT hN hfw hkn hbud B.wr hst (fun mE hE ↦ ?_) hpc).mono fun e hx ↦
    hx.imp_right fun ⟨a1, a2, D, m', d, σ2, l2, hend, hJ, hsame, hkeep⟩ ↦ ?_
  · obtain ⟨g1, g2, g3⟩ := lead_bytes H h Ro L hF48 hS hT hfw hro B.bytes B.wr hE
    refine
      { data := B.data
        vtable := B.vtable
        entry := g1
        tasks := B.tasks
        small := B.small
        byte := g2
        reads := fun c q hc hq ↦ .inl (B.reads c q hc hq)
        writes := B.writes
        wr := g3
        run := fun {o m slot out J₀ I} hA hm hmap hJ ↦ ?_ }
    obtain ⟨stp, hcs, hrn⟩ := B.run
    have hrun : ∀ short, @ClaimRunSlots (Host.because short) rt Sd T sc.tbs False job cell J Slots.none R W (fun c bs d ↦ Q c bs d ∧ bs.Nodup) N (stp short) st.data.dmem := fun short ↦ by
      let _ := Host.because short
      exact (hrn short).nodup
    have huse := use_none (J := J) B.apart (Q := fun c bs d ↦ Q c bs d ∧ bs.Nodup) (fun c bs d d' hc hQ hq ↦ ⟨B.frame c bs d d' hc hQ.1 hq, hQ.2⟩) m.dmem
    refine (ClaimRunSlots.dispatch_each hd hA (ids := False) (N := N) ⟨stp, hcs, fun short c hc m' ks h1 h2 h3 h4 hh h5 ↦ hrun short c hc m' ks h1 h2 h3 h4 hh fun q hq ↦
      (h5 q hq).trans (hm q (hq.1.elim (B.reads c q hc) fun hx ↦ (B.writes c q hc hx).1))⟩ huse hJ (hhole _ _ hA.rtAt.1) (fun h ↦ h.elim)).mono fun st hx ↦ hx.imp_right fun ⟨a, b, w, γ, hγ⟩ ↦ ?_
    have hwp := there_wp hA.there
    subst hwp
    obtain ⟨cs0, gs0, ht0, -, -, ⟨⟨cs, gs, l', ht, hQ, hdis, hU, hst, hnew, hhole, hkept, -, hso⟩, hw, hid⟩⟩ := hγ.out
    obtain ⟨hl1, hl2⟩ := hU id
    refine ⟨a, b, w, ⟨γ.rt, l', hst, hhole, hkept, fun q hq hn ↦ ?_, cs, gs, ht, fun c hc ↦ ⟨(hQ c hc).1.1, (hQ c hc).1.2, fun b hb ↦ ?_⟩, hdis⟩, hw, hid⟩
    · by_cases hs : ∃ w < T, InRange (scratchCell (sc.tbs w) sc.off) scratchCellBytes q
      · obtain ⟨w, hw, hs⟩ := hs
        exact hl2 w hw q hs
      · refine hso q ?_
        rintro ((hx | hx | hx | hx) | hx | hx | ⟨c, hc, hx⟩)
        · exact hq (.inl hx)
        · exact hq (.inr (.inl (.inl hx)))
        · exact hq (.inr (.inl (.inr hx)))
        · exact hq (.inr (.inr (.inl hx)))
        · exact hq (.inr (.inr (.inr hx)))
        · exact hs hx
        · exact hn (B.writes c q (ht.claimOf c hc) hx).2
    · obtain ⟨b1, b2, b3⟩ := (hQ c hc).2 b hb
      have hpos : 0 < b.2 := (hst.1.2.1.2.2 b b1).2.2.2.2.1
      refine ⟨b1, b3.imp_right fun ⟨w, hw, hx⟩ ↦ ⟨w, hw, ?_⟩, fun w hw hx ↦ b2 w hw ?_⟩
      · rw [hx] at hpos ⊢
        unfold lineTok
        rw [ite_eq_left (Nat.pos_of_mul_pos_left hpos)]
        exact List.mem_singleton_self _
      · unfold lineTok at hx
        split at hx
        · exact List.mem_singleton.mp hx
        · exact absurd hx List.not_mem_nil
  · obtain ⟨cs, gs, ht, hQ, hdis⟩ := hend
    refine ⟨a1, a2, { D with run := ?_ }, σ2, l2, cs, gs, ht, fun e' r1 r2 r3 r4 r5 ↦ ?_⟩
    · obtain ⟨m', d, σ1, l1, -, d1, d2, d3⟩ := D.run
      exact ⟨m', d, σ1, l1, trivial, d1, d2, d3⟩
    have hk := hkeep (cs.flatMap gs ++ own) (fun b hb ↦ ?_) ?_ e' r1 r2 r3 r4 r5
    · refine ⟨hk, fun c hc ↦ B.frame c _ d _ (ht.claimOf c hc) (hQ c hc).1 fun q hq ↦ ?_⟩
      have job : J q → e'.dmem.get? q = d.get? q := fun hq ↦ by
        refine (r4 q ?_).trans (hJ q hq)
        rintro rfl
        rcases B.bytes _ hq with hx | hx | hx
        · exact (h.mine H (by omega) (hx.1.mine (own := own) (ps := ps) H (by omega) (by omega))).2.2.2.2 rfl
        · exact (h.mine H (by omega) (.inr (.inr hx))).2.2.2.2 rfl
        · exact (hro.free _ hx).2.2.2 rfl
      rcases hq with hq | hq | ⟨b, hb, hq⟩
      · exact job (B.reads c q (ht.claimOf c hc) hq)
      · exact job (B.writes c q (ht.claimOf c hc) hq).1
      · have hb : b ∈ cs.flatMap gs ++ own := List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hb⟩)
        refine (r4 q fun hx ↦ (hk.mine H (by omega) (.inr (.inr ⟨b, hb, hq⟩))).2.2.2.2 hx).trans (hsame q fun hx ↦ ?_)
        exact hk.own_pool H hb hq (hk.pool_back (.inl (.inl (.inl ⟨hT, .inl hx⟩))))
    · refine (List.mem_append.mp hb).elim (fun hb ↦ .inr ?_) .inl
      obtain ⟨c, hc, hb⟩ := List.mem_flatMap.mp hb
      exact (hQ c hc).2.2 b hb
    · refine List.nodup_append.mpr ⟨List.nodup_flatMap.mpr ⟨fun c hc ↦ (hQ c hc).2.1, ?_⟩, own_nodup h, fun b hb b' hb' he ↦ ?_⟩
      · refine ht.sorted.imp_of_mem fun {c c'} hc hc' hs b hb hb' ↦ hdis c hc c' hc' (fun he ↦ ?_) b hb hb'
        have := (ht.claimOf c hc).1
        rw [← he] at hs
        omega
      · subst he
        obtain ⟨c, hc, hb⟩ := List.mem_flatMap.mp hb
        obtain ⟨-, n2, -⟩ := (hQ c hc).2.2 b hb
        rcases n2 with n2 | ⟨i, hi, n2⟩
        · exact n2 (h.own.live b hb')
        · exact h.offLines b hb' (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, n2.symm⟩)

#guard_axioms disp_blocks

end

end

end ProverAsm.Whir.Open
