module

public import ProverX64V3Clmul.Whir.FnWalk.Copy

/-!
# A function's walk: a call of `memcpy` to or from the frame

`copyG`: a cut whose walk calls `memcpy`, RSP at the frame's base. The copy goes to bytes of the caller that no region of the cut has, or to the bytes `lo` to `hi` of the
frame (`Dst`); it comes from any bytes that the function reads, its frame included (`Src`). The cut after it has no own regions, and may set ghosts (`σ`).
-/

namespace ProverX64V3Clmul.Whir.FnWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Whir.ChunkWalk (toNat_sub toNat_off noH toNat_ofNat_of)

@[expose] public section

/-- A byte of the frame, above its lowest `8`. -/
def FrB (x : Fx) (F : Nat) (g : Nat → BitVec 64) (q : BitVec 64) : Prop := (g 17).toNat + 8 ≤ q.toNat ∧ q.toNat < (rspOf x.m0).toNat ∧ (g 17).toNat + F = (rspOf x.m0).toNat

/-- **Where the copy goes.** -/
def Dst (x : Fx) (L : Lay) (ownA : List (Nat × Nat)) (g : Nat → BitVec 64) (clim : List (Nat × Nat × Nat)) (dst : BitVec 64) (n : Nat) : Prop :=
  (clim = [] ∧ ownA = [] ∧ ∀ i < n, x.Own (dst + BitVec.ofNat 64 i)) ∨ ∃ lo hi, clim = [(0, lo, hi)] ∧ 8 ≤ lo ∧ lo + n ≤ hi ∧ hi ≤ L.F ∧ dst = g 17 + BitVec.ofNat 64 lo

/-- **Where it comes from.** -/
def Src (x : Fx) (L : Lay) (g : Nat → BitVec 64) (src : BitVec 64) (n : Nat) : Prop := ∀ i < n, x.Fix (src + BitVec.ofNat 64 i) ∨ x.Own (src + BitVec.ofNat 64 i) ∨ FrB x L.F g (src + BitVec.ofNat 64 i)

end

public section

variable [Host] {x : Fx} {L : Lay} {k : Nat} {A B : Cut2} {rxA ownA : List (Nat × Nat)} {G : Nat → BitVec 64}
  {P M : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {tr : MachineState → (MachineState → Prop) → Prop} {rt : Runtime}

theorem copyG (h : Ok L.F x) (hC : ConOk x L G) (hmc : ∀ s P, MemCallIn rt.loose x.Rd x.Wr s P → tr s P) (hS : L.F + rt.budget ≤ x.S) (h16 : (g 17).toNat % 16 = 8)
    (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G P) g st) (hsA : Shape L rxA ownA A) (hx : ∀ p ∈ rxA, Reg x.Fix (g p.1) p.2) (ho : OwnOk x ownA g)
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" B.i)) {σ : List (Nat × Sym)} {lim clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ [] [] A B B.rs.length S ((0, 0, L.F) :: lim) clim [] = true) (hcv : covered σ [] A B (0, 0, L.F) = true) (hlb : lim.all (fun r ↦ A.born.contains r.1) = true)
    (hlim : ∀ r ∈ lim, ∀ b n, (A.regions g)[r.1]? = some (b, n) → r.2.2 ≤ n) (hσ : σ.all (fun q ↦ Nat.ble L.N q.1) = true)
    (r1 : rspOf st1.data = g 17) {n : Nat} {dst src : BitVec 64} (e1 : reg st1.data .rdi = dst) (e2 : reg st1.data .rsi = src) (e3 : (reg st1.data .rdx).toNat = n) (h0 : 0 < n)
    (hd : Dst x L ownA g clim dst n) (hs : Src x L g src n) (hdw : NoWrap dst n) (hsw : NoWrap src n) (hap : Apart dst n src n)
    (hal : ∀ d, ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) d) = (B.envAt k (gOf σ (A.envAt k g st.data)) d).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ d, ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) d)).toNat < q.2)
    (hM : ∀ d, (∀ q, ¬ scratch x.m0 x.S q → ¬ InLim (A.envAt k g st.data) lim q → st1.data.dmem.get? q = st.data.dmem.get? q) →
      (∀ i < n, d.get? (dst + BitVec.ofNat 64 i) = st1.data.dmem.get? (src + BitVec.ofNat 64 i)) →
      (∀ q, ¬ InRange dst n q → ¬ ((rspOf x.m0).toNat - x.S ≤ q.toNat ∧ q.toNat < (g 17).toNat) → d.get? q = st1.data.dmem.get? q) → M (gOf σ (A.envAt k g st.data)) d) :
    Eventually tr (fun st2 ↦ At2 k x.m0 L.F (x.Out L.F) noH B (PB x L.N G M) (gOf σ (A.envAt k g st.data)) st2) st1 := by
  have hrsp := h.rsp
  have hfb := h.fb hA.fixed
  have hroom := h.room
  have hP := hA.p
  have hlimW : writesWithin S ((0, 0, L.F) :: lim) = true := by
    have := hok
    unfold callOk2 at this
    simp only [Bool.and_eq_true] at this
    exact this.1.1.1.1.2
  have hown : ∀ q, InLim (A.envAt k g st.data) lim q → x.Own q := by
    rintro q ⟨r, hr, bb, sz, hb, e1, e2⟩
    have hbo := List.all_eq_true.mp hlb r hr
    rw [List.contains_eq_mem, decide_eq_true_eq] at hbo
    have hle := hlim r hr bb sz hb
    rcases hsA.regions (g := g) hb with ⟨-, -, hn, -⟩ | ⟨-, -, hn, -⟩ | ⟨i, p, -, -, -, hp, rfl, rfl⟩
    · exact absurd hbo hn
    · exact absurd hbo hn
    · obtain ⟨hw, -, hW⟩ := ho.reg p (List.mem_of_getElem? hp)
      obtain ⟨o, ho, rfl⟩ := addr_of_range (b := g p.1) (a := q) (n := p.2) (by omega) (by omega)
      exact hW o ho
  have hsame : ∀ q, ¬ scratch x.m0 x.S q → ¬ InLim (A.envAt k g st.data) lim q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq hl ↦
    hm.sameOutside_within hA.wf hlimW q fun hq' ↦ by
      rcases inLim_append.mp (show InLim (A.envAt k g st.data) ([(0, 0, L.F)] ++ lim) q from hq') with hq' | hq'
      · exact hq (h.limF hsA hA.fixed hq')
      · exact hl hq'
  have hk0 := hm.kept_ro hA.wf
  have hk1 : Kept x.m0.dmem st1.data.dmem := fun q hq ↦ hk0 q (hA.kept q hq)
  have nsc : ∀ q, x.Fix q ∨ x.Own q → ¬ scratchRet x.m0 x.S q := fun q hq hs ↦ hq.elim (h.off q hs).1 (h.off q hs).2
  have nS : ∀ q, x.Fix q ∨ x.Own q → ¬ scratch x.m0 x.S q := fun q hq hs ↦ nsc q hq (LibcWitness.scratch_scratchRet hs)
  have sc : ∀ q, scratch st1.data rt.budget q ↔ (g 17).toNat - rt.budget ≤ q.toNat ∧ q.toNat < (g 17).toNat := fun q ↦ by
    unfold scratch
    rw [r1, inRange_iff (by rw [toNat_sub (by omega)]; omega), toNat_sub (by omega)]
    omega
  have scR : ∀ q, scratchRet st1.data rt.budget q ↔ (g 17).toNat - rt.budget ≤ q.toNat ∧ q.toNat < (g 17).toNat + 8 := fun q ↦ by
    unfold scratchRet
    rw [r1, inRange_iff (by rw [toNat_sub (by omega)]; omega), toNat_sub (by omega)]
    omega
  have scIn : ∀ q, scratchRet st1.data rt.budget q → scratchRet x.m0 x.S q := fun q hq ↦ by
    have := (scR q).1 hq
    exact (h.scrR q).2 (by omega)
  have hmap : ∀ q, scratchRet x.m0 x.S q → (st1.data.dmem.get? q).isSome := fun q hq ↦ by
    have hq := (h.scrR q).1 hq
    obtain ⟨o, ho, rfl⟩ := addr_of_range (b := rspOf x.m0 - BitVec.ofNat 64 x.S) (n := x.S + 8) (a := q)
      (by rw [toNat_sub hrsp.1]; exact hq.1) (by rw [toNat_sub hrsp.1]; omega)
    exact hk1 _ (h.stk.2.2 o ho)
  have mO : ∀ q, x.Fix q ∨ x.Own q → (st1.data.dmem.get? q).isSome := fun q hq ↦ hk1 q (hq.elim (h.fixMap q) (h.ownMap q))
  have inAt : ∀ {a : BitVec 64} {m i : Nat}, NoWrap a m → i < m → InRange a m (a + BitVec.ofNat 64 i) := fun hw hi ↦ by
    rw [inRange_iff hw, toNat_off hw hi]; omega
  have at_ : ∀ {a q : BitVec 64} {m : Nat}, NoWrap a m → InRange a m q → ∃ i < m, q = a + BitVec.ofNat 64 i := fun hw hq ↦ by
    have := (inRange_iff hw).1 hq
    exact addr_of_range this.1 this.2
  have frS : ∀ q, FrB x L.F g q → scratchRet x.m0 x.S q := fun q hq ↦ (h.scrR q).2 (by unfold FrB at hq; omega)
  -- the bytes written and read
  have dB : ∀ i < n, x.Own (dst + BitVec.ofNat 64 i) ∨ FrB x L.F g (dst + BitVec.ofNat 64 i) := fun i hi ↦ by
    rcases hd with ⟨-, -, hd⟩ | ⟨lo, hi', -, h1, h2, h3, rfl⟩
    · exact .inl (hd i hi)
    · refine .inr ?_
      have hN : NoWrap (g 17) (L.F + 8) := by unfold NoWrap; omega
      unfold FrB
      rw [add_ofNat_add, toNat_off hN (by omega)]; omega
  have sB : ∀ i < n, scratchRet x.m0 x.S (src + BitVec.ofNat 64 i) ∨ x.Fix (src + BitVec.ofNat 64 i) ∨ x.Own (src + BitVec.ofNat 64 i) := fun i hi ↦
    (hs i hi).elim (fun q ↦ .inr (.inl q)) fun q ↦ q.elim (fun q ↦ .inr (.inr q)) fun q ↦ .inl (frS _ q)
  have sM : ∀ i < n, (st1.data.dmem.get? (src + BitVec.ofNat 64 i)).isSome := fun i hi ↦ (sB i hi).elim (hmap _) (mO _)
  have dM : ∀ i < n, (st1.data.dmem.get? (dst + BitVec.ofNat 64 i)).isSome := fun i hi ↦ (dB i hi).elim (fun q ↦ mO _ (.inr q)) fun q ↦ hmap _ (frS _ q)
  have dOff : ∀ i < n, ¬ ((rspOf x.m0).toNat - x.S ≤ (dst + BitVec.ofNat 64 i).toNat ∧ (dst + BitVec.ofNat 64 i).toNat < (g 17).toNat + 8) := fun i hi hc ↦ by
    rcases dB i hi with q | q
    · exact nsc _ (.inr q) ((h.scrR _).2 (by omega))
    · unfold FrB at q; omega
  have stk : ∀ n ≤ rt.budget, StackOk st1.data n := fun n hn ↦ by
    refine ⟨by rw [r1]; omega, by rw [r1]; omega, fun i hi ↦ hmap _ (scIn _ ((scR _).2 ?_))⟩
    have e : (g 17 - BitVec.ofNat 64 n).toNat = (g 17).toNat - n := toNat_sub (by omega)
    rw [r1, toNat_off (n := n + 8) (by unfold NoWrap; omega) hi, e]; omega
  have hpre : MemcpyPre st1.data := by
    refine ⟨stk 0 (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e1, e3]; exact dM
    · rw [e2, e3]; exact sM
    · rw [e1, e3]; exact hdw
    · rw [e2, e3]; exact hsw
    · rw [e1, e2, e3]; exact hap
    · rw [e1, e3, r1]
      unfold Apart
      by_cases hc : (g 17).toNat + 8 ≤ dst.toNat
      · exact .inr hc
      · refine .inl ?_
        refine Classical.byContradiction fun hcc ↦ ?_
        have h1 := dOff 0 h0
        rw [toNat_off hdw h0] at h1
        have := dOff ((rspOf x.m0).toNat - x.S - dst.toNat) (by omega)
        rw [toNat_off hdw (by omega)] at this
        omega
  have hdf : CallRule st1.data := ⟨by rw [r1]; exact h16, hm.df.trans hP.df⟩
  obtain ⟨hpc1, hret⟩ := hpc
  obtain ⟨d1, pc1⟩ := st1
  simp only at hpc1
  subst hpc1
  refine .step _ (RetOf (fun m m' ↦ UpToScratch rt.budget MemcpyPost m m' ∧ m'.df = false) d1) (hmc _ _ (.inl ⟨rt.budget, Nat.le_refl _, rfl, hpre,
    stk _ (Nat.le_refl _), .loose hdf, fun q hq ↦ ?_, fun q hq ↦ ?_, fun _ h ↦ h⟩)) fun st2 ⟨hpc2, hsp2, hq2⟩ ↦ .done _ ?_
  · rcases hq with hq | hq
    · simp only [e2, e3] at hq
      obtain ⟨i, hi, rfl⟩ := at_ hsw hq
      exact (sB i hi).elim (fun q ↦ .inr (.inr q)) fun q ↦ q.imp_right .inl
    · exact .inr (.inr (scIn q hq))
  · rcases hq with hq | hq
    · simp only [e1, e3] at hq
      obtain ⟨i, hi, rfl⟩ := at_ hdw hq
      exact (dB i hi).imp_right (frS _)
    · exact .inr (scIn q (LibcWitness.scratch_scratchRet hq))
  have eff : ∀ m2 : MachineData, (UpToScratch rt.budget MemcpyPost d1 m2 ∧ m2.df = false) →
      (SameOutside d1.dmem m2.dmem fun q ↦ InRange dst n q ∨ scratch d1 rt.budget q) ∧
        (∀ i < n, m2.dmem.get? (dst + BitVec.ofNat 64 i) = d1.dmem.get? (src + BitVec.ofNat 64 i)) ∧
        (∀ r, calleeSaved r = true → m2.regs.get64 r = d1.regs.get64 r) ∧ Kept d1.dmem m2.dmem ∧ m2.df = false := by
    rintro m2 ⟨⟨⟨d, ⟨-, hby, hso, hsaved⟩, hsc⟩, hkept⟩, hdf⟩
    rw [e1, e2, e3] at hby
    rw [e1, e3] at hso
    refine ⟨fun q hq ↦ (hsc q fun hs ↦ hq (.inr hs)).trans (hso q fun ho ↦ hq (.inl ho)), fun i hi ↦ ?_, hsaved.1, hkept, hdf⟩
    have hns : ¬ scratch d1 rt.budget (dst + BitVec.ofNat 64 i) := fun hs ↦ by
      have := (sc _).1 hs
      exact dOff i hi (by omega)
    have hl : (NativeRustcX64.bytesOf d1.dmem src n).length = n := by simp [NativeRustcX64.bytesOf]
    have := hby i (by rw [hl]; exact hi)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (sM i hi)
    rw [(hsc _ hns).trans this, hb]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    rw [hb]; rfl
  refine At2.call_result (σ := σ) (res := []) (resM := []) (H' := noH) (P' := PB x L.N G M)
    (Rc := fun q ↦ scratch d1 rt.budget q ∨ clim = [] ∧ InRange dst n q) (Qc := fun m m' ↦ UpToScratch rt.budget MemcpyPost m m' ∧ m'.df = false) hA hm rfl hok (hpc2.trans hret) hsp2 hq2 fun st2 hq ↦ ?_
  obtain ⟨f1, f2, f3, f4, f5⟩ := eff _ hq
  have eg : gC σ [] [] (A.envAt k g st.data) st2.data = gOf σ (A.envAt k g st.data) := funext fun _ ↦ rfl
  rw [eg]
  have hc : ∀ j, 18 ≤ j → j < L.N → gOf σ (A.envAt k g st.data) j = G j := fun j h1 h3 ↦ (ChunkWalk.gOf_low hσ _ h3).trans (hP.con j h1 h3)
  have hb0 : (A.envAt k g st.data).regions[0]? = some (g 17, L.F + 8) := by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, hsA.rs]; rfl
  -- what stays
  have keep : ∀ q, ¬ InRange dst n q → ¬ scratch d1 rt.budget q → st2.data.dmem.get? q = d1.dmem.get? q := fun q h1 h2 ↦ f1 q fun hn ↦ hn.elim h1 h2
  have nd : ∀ q, x.Fix q ∨ (¬ x.Own q ∧ ¬ scratchRet x.m0 x.S q) → ¬ InRange dst n q := fun q hq hr ↦ by
    obtain ⟨i, hi, rfl⟩ := at_ hdw hr
    rcases dB i hi with h1 | h1
    · exact hq.elim (fun hq ↦ h.apart _ hq h1) fun hq ↦ hq.1 h1
    · exact hq.elim (fun hq ↦ nsc _ (.inl hq) (frS _ h1)) fun hq ↦ hq.2 (frS _ h1)
  refine ⟨⟨f1.mono fun q hq ↦ ?_, fun q hq ↦ ?_, fun r' bb n' hb i hi hs ↦ ?_, f4, f3⟩, fun c hc ↦ absurd hc List.not_mem_nil,
    fun r hr b n' hb ↦ absurd (regions_lt hb) (by omega), hal _, hbd _, fun q hq ↦ ?_,
    ⟨f5, hc, fun q hq ↦ ?_, fun q hq ↦ f4 q (mO q (.inr hq)), fun q h1 h2 ↦ ?_, hM _ hsame f2 fun q h1 h2 ↦ keep q h1 fun hs ↦ h2 (by have := (sc q).1 hs; omega)⟩⟩
  · rcases hq with hq | hq
    · rcases hd with ⟨hc, -⟩ | ⟨lo, hi', hc, h1, h2, h3, rfl⟩
      · exact .inr (.inl (.inr ⟨hc, hq⟩))
      · refine .inl ?_
        rw [hc]
        refine ⟨_, List.mem_singleton_self _, g 17, L.F + 8, hb0, ?_⟩
        have hN : NoWrap (g 17) (L.F + 8) := by unfold NoWrap; omega
        have := (inRange_iff hdw).1 hq
        rw [toNat_off hN (by omega)] at this
        simp only; omega
    · exact .inr (.inl (.inl hq))
  · rcases hq with hq | ⟨hc, hq⟩
    · have := (sc q).1 hq
      exact .inl (.inr (by omega))
    · obtain ⟨i, hi, rfl⟩ := at_ hdw hq
      rcases hd with ⟨-, -, hd⟩ | ⟨lo, hi', hc', -⟩
      · exact .inl (.inl (hd i hi))
      · rw [hc'] at hc; cases hc
  · rcases hs with hs | ⟨hc, hs⟩
    · have hs := (sc _).1 hs
      rcases hsA.regions (g := g) hb with ⟨-, -, -, rfl, rfl⟩ | ⟨-, -, -, p', hp', rfl, rfl⟩ | ⟨j, p', -, -, -, hp', rfl, rfl⟩
      · have := (h.frameB hA.fixed hi).2
        omega
      · have hR := (regs_of hC hP.con hx ho).ro p' hp'
        exact (h.off _ ((h.scrR _).2 (by omega))).1 (hR.2.2 i hi)
      · exact (h.off _ ((h.scrR _).2 (by omega))).2 ((ho.reg p' (List.mem_of_getElem? hp')).2.2 i hi)
    · rcases hd with ⟨-, ho0, hd⟩ | ⟨lo, hi', hc', -⟩
      · obtain ⟨j, hj, e⟩ := at_ hdw hs
        have hO := hd j hj
        rw [← e] at hO
        rcases hsA.regions (g := g) hb with ⟨-, -, -, rfl, rfl⟩ | ⟨-, -, -, p', hp', rfl, rfl⟩ | ⟨j, p', -, -, -, hp', rfl, rfl⟩
        · exact (h.off _ (h.frameB hA.fixed hi).1).2 hO
        · exact h.apart _ (((regs_of hC hP.con hx ho).ro p' hp').2.2 i hi) hO
        · rw [ho0] at hp'; cases hp'
      · rw [hc'] at hc; cases hc
  · rcases hq with hq | hq
    · rw [hsA.dirty] at hq
      have fr : ∀ q, InLim (A.envAt k g st.data) [(0, 0, L.F)] q → InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st2.data) B.dirty q := fun q hq ↦
        covered_all (σ := σ) (ex := []) (fun _ _ ↦ rfl) (l := [(0, 0, L.F)]) (by simp [hcv]) hq
      rcases inLim_append.mp hq with hq | hq
      · rcases inLim_append.mp (show InLim (A.envAt k g st.data) ([(0, 0, L.F), (0, 0, L.F)] ++ lim) q from hq) with hq | hq
        · rcases inLim_append.mp (show InLim (A.envAt k g st.data) ([(0, 0, L.F)] ++ [(0, 0, L.F)]) q from hq) with hq | hq <;> exact .inl (fr q hq)
        · exact .inr (.inr (.inl (.inl (hown q hq))))
      · rcases hd with ⟨hc, -⟩ | ⟨lo, hi', hc, h1, h2, h3, -⟩
        · rw [hc] at hq; obtain ⟨_, h, _⟩ := hq; cases h
        · rw [hc] at hq
          obtain ⟨p', hp', bb, sz, hb, h4, h5⟩ := hq
          obtain rfl := List.mem_singleton.mp hp'
          exact .inl (fr q ⟨_, List.mem_singleton_self _, bb, sz, hb, by simp only at h4 h5 ⊢; omega⟩)
    · exact hq.elim
  · exact ((keep q (nd q (.inl hq)) fun hs ↦ nS q (.inl hq) ((h.scr q).2 (by have := (sc q).1 hs; omega))).trans (hsame q (nS q (.inl hq)) fun hl ↦ h.apart q hq (hown q hl))).trans (hP.fix q hq)
  · have n1 : ¬ scratch x.m0 x.S q := fun hs ↦ h2 (LibcWitness.scratch_scratchRet hs)
    exact ((keep q (nd q (.inr ⟨h1, h2⟩)) fun hs ↦ n1 ((h.scr q).2 (by have := (sc q).1 hs; omega))).trans (hsame q n1 fun hl ↦ h1 (hown q hl))).trans (hP.off q h1 h2)

end

end ProverX64V3Clmul.Whir.FnWalk
