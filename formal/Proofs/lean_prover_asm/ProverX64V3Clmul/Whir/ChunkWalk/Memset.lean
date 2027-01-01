module

public import ProverX64V3Clmul.Whir.ChunkWalk.Bounds
public import Elf.X64.Sym.Cfg.Call2

/-!
# WHIR's chunk jobs: `memset` of an array of the claim's stack

`memsetL`: a cut whose walk calls `memset` with RSP at the base of its first own region, to clear its second own region, just above the first. The callee's stack is the
claim's, below both. After the call every byte of the array is `0`, and the facts of the cut hold again.

`memsetO`: a call that clears memory of the claim's stack above the only own region, of which the cuts say nothing.
-/

namespace ProverX64V3Clmul.Whir.ChunkWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks

@[expose] public section

/-- **The check of the call**, from the walk's state `S` at the call to the cut `B` after it; region `r` is the first own one. -/
def memsetOk (L : Lay) (rx : List (Nat × Nat)) (jl nl ja N : Nat) (A B : Cut2) (S : SState) : Bool :=
  let r := (L.ro ++ rx).length + 1
  callOk2 [] [] [] A B A.rs.length S ((0, 0, L.F) :: ownLim L rx [(jl, nl), (ja, N)]) [(r + 1, 0, N)] [] && covered [] [] A B (0, 0, L.F) &&
    (S.reg .rsp == some (.ptr r 0) && S.reg .rdi == some (.ptr r nl) && S.reg .rsi == some (.lit 0) && S.reg .rdx == some (.lit N)) &&
    Nat.blt N (2 ^ 64) && Nat.ble 8 nl

/-- The check of a call that clears memory outside the regions: `r` is the only own one. -/
def memsetOkO (L : Lay) (rx : List (Nat × Nat)) (jl nl : Nat) (A B : Cut2) (S : SState) : Bool :=
  callOk2 [] [] [] A B A.rs.length S ((0, 0, L.F) :: ownLim L rx [(jl, nl)]) [] [] && covered [] [] A B (0, 0, L.F) &&
    (S.reg .rsp == some (.ptr ((L.ro ++ rx).length + 1) 0)) && Nat.ble 8 nl

end

public section

variable [Host] {x : Ctx} {L : Lay} {k : Nat} {A B : Cut2} {rx : List (Nat × Nat)} {G : Nat → BitVec 64} {dT : DataMem} {a b : Nat}
  {Q : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {tr : MachineState → (MachineState → Prop) → Prop} {rt : Runtime}

theorem memsetL (h : Ok L.F x) (hC : ConOk x L G) (hms : ∀ s P, MemCallIn rt.loose x.Rd x.Wr s P → tr s P)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k x.m0 L.F (x.Out L.F) noH A P g st) (hP : PB x L.N G dT a b Q g st.data)
    {jl nl ja N : Nat} (hsA : ShapeL L rx [(jl, nl), (ja, N)] A) (hsB : ShapeL L rx [(jl, nl), (ja, N)] B) (hx : ∀ p ∈ rx, RdReg x (g p.1) p.2)
    (hst : StOwn L.F x [(jl, nl), (ja, N)] g) (hlow : (rspOf x.m0).toNat - x.S + rt.budget ≤ (g jl).toNat) (hja : g ja = g jl + BitVec.ofNat 64 nl)
    (h16 : (g jl).toNat % 16 = 8) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memset" i)) (hi : B.i = i) (hok : memsetOk L rx jl nl ja N A B S = true)
    (hal : ∀ d, ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ d, ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g d)).toNat < q.2) {M : (Nat → BitVec 64) → DataMem → Prop}
    (hM : ∀ d, (∀ i < N, d.get? (g ja + BitVec.ofNat 64 i) = some 0) → M g d) :
    Eventually tr (fun st2 ↦ At2 k x.m0 L.F (x.Out L.F) noH B (fun g d ↦ PB x L.N G dT a b Q g d ∧ M g d.dmem) g st2) st1 := by
  simp only [memsetOk, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, Nat.ble_eq] at hok
  obtain ⟨⟨⟨⟨hok, hcv⟩, ⟨⟨rsp, rdi⟩, rsi⟩, rdx⟩, hN64⟩, hnl⟩ := hok
  have hrsp := h.rsp
  have hroom := h.room
  have hlim : writesWithin S ((0, 0, L.F) :: ownLim L rx [(jl, nl), (ja, N)]) = true := by
    have := hok
    unfold callOk2 at this
    simp only [Bool.and_eq_true] at this
    exact this.1.1.1.1.2
  -- the two regions
  obtain ⟨wl, -, hl⟩ := hst.1 (jl, nl) (by simp)
  obtain ⟨wa, hN0, ha⟩ := hst.1 (ja, N) (by simp)
  simp only at wl hl wa hN0 ha
  have hal' := ha (N - 1) (by omega)
  have hap : (g jl).toNat + nl ≤ (g ja).toNat := by
    have hap : Apart (g jl) nl (g ja) N := by simpa using hst.2
    have := hl (nl - 1) (by omega)
    rw [toNat_off wl (by omega)] at this
    have e := congrArg BitVec.toNat hja
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at e
    have := (g jl).isLt
    have := (rspOf x.m0).isLt
    unfold Apart at hap; omega
  rw [toNat_off wa (by omega)] at hal'
  have rg : ∀ i, (A.regions g)[(L.ro ++ rx).length + 1 + i]? = (([(jl, nl), (ja, N)] : List (Nat × Nat))[i]?).map fun p ↦ (g p.1, p.2) := fun i ↦ by
    rw [Cut.regions_get, hsA.rs, show (L.ro ++ rx).length + 1 + i = ((L.ro ++ rx).length + i) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  have b1 : (A.envAt k g st.data).base ((L.ro ++ rx).length + 1) = g jl := Env.base_eq (env := A.envAt k g st.data) (rg 0)
  -- the arguments
  have r1 : rspOf st1.data = g jl := ((hm.regs _ _ rsp).trans (BitVec.add_zero _)).trans b1
  have r2 : reg st1.data .rdi = g ja := by
    rw [hja, ← b1]; exact (hm.regs _ _ rdi).trans (by show _ + BitVec.ofInt 64 (nl : Int) = _; rw [BitVec.ofInt_natCast])
  have r3 : reg st1.data .rsi = 0 := hm.regs _ _ rsi
  have r4 : (reg st1.data .rdx).toNat = N := (congrArg BitVec.toNat (hm.regs _ _ rdx)).trans (toNat_ofNat_of hN64)
  have hk1 : Kept x.m0.dmem st1.data.dmem := fun q hq ↦ hm.kept_ro hA.wf q (hA.kept q hq)
  have hmap : ∀ q, scratchRet x.m0 x.S q → (st1.data.dmem.get? q).isSome := fun q hq ↦ by
    have hq := (h.scrR q).1 hq
    obtain ⟨o, ho, rfl⟩ := addr_of_range (b := rspOf x.m0 - BitVec.ofNat 64 x.S) (n := x.S + 8) (a := q)
      (by rw [toNat_sub hrsp.1]; exact hq.1) (by rw [toNat_sub hrsp.1]; omega)
    exact hk1 _ (h.stk.2.2 o ho)
  have hl0 := hl 0 (by omega)
  have hl7 := hl 7 (by omega)
  rw [toNat_off wl (by omega)] at hl0 hl7
  have sc : ∀ q, scratch st1.data rt.budget q ↔ (g jl).toNat - rt.budget ≤ q.toNat ∧ q.toNat < (g jl).toNat := fun q ↦ by
    unfold scratch
    rw [r1, inRange_iff (by rw [toNat_sub (by omega)]; omega), toNat_sub (by omega)]
    omega
  have scR : ∀ q, scratchRet st1.data rt.budget q ↔ (g jl).toNat - rt.budget ≤ q.toNat ∧ q.toNat < (g jl).toNat + 8 := fun q ↦ by
    unfold scratchRet
    rw [r1, inRange_iff (by rw [toNat_sub (by omega)]; omega), toNat_sub (by omega)]
    omega
  have scIn : ∀ q, scratchRet st1.data rt.budget q → scratchRet x.m0 x.S q := fun q hq ↦ by
    have := (scR q).1 hq
    exact (h.scrR q).2 (by omega)
  have dIn : ∀ q, InRange (g ja) N q → ∃ i < N, q = g ja + BitVec.ofNat 64 i := fun q hq ↦ by
    have := (inRange_iff wa).1 hq
    exact addr_of_range this.1 this.2
  have dSc : ∀ q, InRange (g ja) N q → scratch x.m0 x.S q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := dIn q hq
    have := ha i hi
    exact (h.scr _).2 ⟨this.1, by omega⟩
  have stk : ∀ n ≤ rt.budget, StackOk st1.data n := fun n hn ↦ by
    refine ⟨by rw [r1]; omega, by rw [r1]; omega, fun i hi ↦ hmap _ (scIn _ ((scR _).2 ?_))⟩
    have e : (g jl - BitVec.ofNat 64 n).toNat = (g jl).toNat - n := toNat_sub (by omega)
    rw [r1, toNat_off (n := n + 8) (by unfold NoWrap; omega) hi, e]; omega
  have hpre : MemsetPre st1.data := by
    refine ⟨stk 0 (Nat.zero_le _), ?_, ?_, ?_⟩
    · rw [r2, r4]
      exact fun i hi ↦ hmap _ (LibcWitness.scratch_scratchRet ((h.scr _).2 (by have := ha i hi; omega)))
    · rw [r2, r4]; exact wa
    · rw [r2, r4, r1]; unfold Apart; omega
  have hdf : CallRule st1.data := ⟨by rw [r1]; exact h16, hm.df.trans hP.df⟩
  obtain ⟨hpc1, hret⟩ := hpc
  obtain ⟨d1, pc1⟩ := st1
  simp only at hpc1
  subst hpc1
  refine .step _ (RetOf (fun m m' ↦ UpToScratch rt.budget MemsetPost m m' ∧ m'.df = false) d1) (hms _ _ (.inr (.inr (.inl ⟨rt.budget, Nat.le_refl _, rfl, hpre,
    stk _ (Nat.le_refl _), .loose hdf, fun q hq ↦ .inr (.inr (scIn q hq)), fun q hq ↦ .inr ?_, fun _ h ↦ h⟩)))) fun st2 ⟨hpc2, hsp2, hq2⟩ ↦ .done _ ?_
  · rcases hq with hq | hq
    · simp only [r2, r4] at hq
      exact LibcWitness.scratch_scratchRet (dSc q hq)
    · exact scIn q (LibcWitness.scratch_scratchRet hq)
  have eff : ∀ m2 : MachineData, (UpToScratch rt.budget MemsetPost d1 m2 ∧ m2.df = false) →
      (SameOutside d1.dmem m2.dmem fun q ↦ InRange (g ja) N q ∨ scratch d1 rt.budget q) ∧ (∀ i < N, m2.dmem.get? (g ja + BitVec.ofNat 64 i) = some 0) ∧
        (∀ r, calleeSaved r = true → m2.regs.get64 r = d1.regs.get64 r) ∧ Kept d1.dmem m2.dmem ∧ m2.df = false := by
    rintro m2 ⟨⟨⟨d, ⟨-, hby, hso, hsaved⟩, hsc⟩, hkept⟩, hdf⟩
    rw [r2, r4] at hby hso
    refine ⟨fun q hq ↦ (hsc q fun hs ↦ hq (.inr hs)).trans (hso q fun ho ↦ hq (.inl ho)), fun i hi ↦ ?_, hsaved.1, hkept, hdf⟩
    have e : g ja + BitVec.ofNat 64 i = g ja + BitVec.ofNat 64 i := rfl
    have hns : ¬ scratch d1 rt.budget (g ja + BitVec.ofNat 64 i) := fun hs ↦ by
      have := (sc _).1 hs
      rw [toNat_off wa hi] at this; omega
    have := hby i (by rw [List.length_replicate]; exact hi)
    rw [List.getElem_replicate, r3] at this
    exact (hsc _ hns).trans this
  have hpc2' : st2.pc = Host.addrOf (k + i) := by
    rw [hpc2, hret]
  refine At2.call_result (σ := []) (res := []) (resM := []) (H' := noH) (P' := fun g d ↦ PB x L.N G dT a b Q g d ∧ M g d.dmem)
    (Rc := fun q ↦ scratch d1 rt.budget q) (Qc := fun m m' ↦ UpToScratch rt.budget MemsetPost m m' ∧ m'.df = false) hA hm hi hok hpc2' hsp2 hq2 fun st2 hq ↦ ?_
  obtain ⟨e1, e2, e3, e4, e5⟩ := eff _ hq
  have eg : gC [] [] [] (A.envAt k g st.data) st2.data = g := funext fun _ ↦ rfl
  rw [eg]
  have hg : x.J.Grown x.m0 x.S b b st.data.dmem st2.data.dmem := by
    refine grown_frame _ (fun q hq ↦ (e1 q fun hn ↦ hq ?_).trans ((hm.sameOutside_within hA.wf hlim) q fun hn ↦ hq ?_)) fun q hq ↦ e4 q (hm.kept_ro hA.wf q hq)
    · rcases hn with hn | hn
      · exact dSc q hn
      · have := (sc q).1 hn
        exact (h.scr q).2 (by omega)
    · rcases lim_own h hsA hA.fixed hn with hn | ⟨p, hp, i, hi, rfl⟩
      · exact hn.1
      · have := (hst.1 p hp).2.2 i hi
        exact (h.scr _).2 ⟨this.1, by omega⟩
  have hinv : x.J.ChunkInv st2.data.dmem := hg.inv h.ok hP.inv h.off hP.bn
  refine ⟨⟨e1.mono fun q hq ↦ ?_, fun q hq ↦ .inl (.inr ?_), fun r bb n hb i hi hs ↦ ?_, e4, e3⟩, fun c hc ↦ absurd hc List.not_mem_nil,
    fresh2_none (by rw [hsA.rs, hsB.rs]), hal _, hbd _, fun q hq ↦ ?_,
    ⟨⟨e5, hP.con, hP.ab, hP.bn, hP.inv0, hinv, hP.grown.trans h.ok hP.inv0 h.off hg hP.ab (Nat.le_refl _) hP.bn, hP.q⟩, hM _ e2⟩⟩
  · rcases hq with hq | hq
    · have := (inRange_iff wa).1 hq
      exact .inl ⟨_, List.mem_singleton_self _, g ja, N, rg 1, this⟩
    · exact .inr (.inl hq)
  · have := (sc q).1 hq
    omega
  · have hs := (sc _).1 hs
    rcases hsA.regions (g := g) hb with ⟨-, -, -, rfl, rfl⟩ | ⟨-, -, -, p, hp, rfl, rfl⟩ | ⟨j, -, -, -, p, hp, rfl, rfl⟩
    · have := (h.frameB hA.fixed hi).2
      have := h.fb hA.fixed
      omega
    · have hR := (regs_of hC hP.con hx hst.own).ro p hp
      exact h.off _ ((h.scrR _).2 (by omega)) (.inl (hR.2.2 i hi))
    · have hp := List.mem_of_getElem? hp
      have hw := toNat_off (hst.1 p hp).1 hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp only at hw hs <;> omega
  · rcases hq with hq | hq
    · have cov : ∀ {q}, InLim (A.envAt k g st.data) [(0, 0, L.F)] q → InLim (B.envAt k g st2.data) B.dirty q := fun hq ↦
        covered_all (σ := []) (ex := []) (g' := g) (fun _ _ ↦ rfl) (l := [(0, 0, L.F)]) (by simp [hcv]) hq
      rw [hsA.dirty] at hq
      rcases inLim_append.mp hq with hq | hq
      · rcases inLim_append.mp hq with hq | hq
        · exact .inl (cov hq)
        · rcases lim_own h hsA hA.fixed hq with hq | ⟨p, hp, i, hi, rfl⟩
          · exact .inl (cov hq.2)
          · exact .inr (.inr (.inl (.inr ((hst.1 p hp).2.2 i hi))))
      · obtain ⟨p, hp, bb, sz, hb, h1, h2⟩ := hq
        obtain rfl := List.mem_singleton.mp hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((rg 1).symm.trans hb))
        have := (h.scr q).1 (dSc q ((inRange_iff wa).2 ⟨h1, h2⟩))
        obtain ⟨i, hi, rfl⟩ := dIn q ((inRange_iff wa).2 ⟨h1, h2⟩)
        exact .inr (.inr (.inl (.inr (ha i hi))))
    · exact hq.elim

/-- **The same call, of memory of the claim's stack that no region holds**: `N` bytes from `a` on, above the region. The bytes above the region and outside these stay. -/
theorem memsetO (h : Ok L.F x) (hC : ConOk x L G) (hms : ∀ s P, MemCallIn rt.loose x.Rd x.Wr s P → tr s P)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k x.m0 L.F (x.Out L.F) noH A P g st) (hP : PB x L.N G dT a b Q g st.data)
    {jl nl : Nat} (hsA : ShapeL L rx [(jl, nl)] A) (hsB : ShapeL L rx [(jl, nl)] B) (hx : ∀ p ∈ rx, RdReg x (g p.1) p.2)
    (hst : StOwn L.F x [(jl, nl)] g) (hlow : (rspOf x.m0).toNat - x.S + rt.budget ≤ (g jl).toNat) (h16 : (g jl).toNat % 16 = 8) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memset" i)) (hi : B.i = i)
    (hok : memsetOkO L rx jl nl A B S = true) {e : BitVec 64} {N : Nat} (hrdi : reg st1.data .rdi = e) (hrdx : (reg st1.data .rdx).toNat = N)
    (hlo : (g jl).toNat + nl ≤ e.toNat) (hhi : e.toNat + N + L.F ≤ (rspOf x.m0).toNat)
    (hal : ∀ d, ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ d, ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g d)).toNat < q.2) {M : (Nat → BitVec 64) → DataMem → Prop}
    (hM : ∀ d, (∀ q, (g jl).toNat + nl ≤ q.toNat → q.toNat + L.F < (rspOf x.m0).toNat → ¬ InRange e N q → d.get? q = st.data.dmem.get? q) → M g d) :
    Eventually tr (fun st2 ↦ At2 k x.m0 L.F (x.Out L.F) noH B (fun g d ↦ PB x L.N G dT a b Q g d ∧ M g d.dmem) g st2) st1 := by
  simp only [memsetOkO, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hok
  obtain ⟨⟨⟨hok, hcv⟩, rsp⟩, hnl⟩ := hok
  have hrsp := h.rsp
  have hroom := h.room
  have hlim : writesWithin S ((0, 0, L.F) :: ownLim L rx [(jl, nl)]) = true := by
    have := hok
    unfold callOk2 at this
    simp only [Bool.and_eq_true] at this
    exact this.1.1.1.1.2
  obtain ⟨wl, -, hl⟩ := hst.1 (jl, nl) (by simp)
  simp only at wl hl
  have we : NoWrap e N := by unfold NoWrap; omega
  have rg : (A.regions g)[(L.ro ++ rx).length + 1]? = some (g jl, nl) := by
    rw [Cut.regions_get, hsA.rs, List.getElem?_cons_succ, List.getElem?_append_right (by omega), Nat.sub_self]; rfl
  have b1 : (A.envAt k g st.data).base ((L.ro ++ rx).length + 1) = g jl := Env.base_eq (env := A.envAt k g st.data) rg
  have r1 : rspOf st1.data = g jl := ((hm.regs _ _ rsp).trans (BitVec.add_zero _)).trans b1
  have hk1 : Kept x.m0.dmem st1.data.dmem := fun q hq ↦ hm.kept_ro hA.wf q (hA.kept q hq)
  have hmap : ∀ q, scratchRet x.m0 x.S q → (st1.data.dmem.get? q).isSome := fun q hq ↦ by
    have hq := (h.scrR q).1 hq
    obtain ⟨o, ho, rfl⟩ := addr_of_range (b := rspOf x.m0 - BitVec.ofNat 64 x.S) (n := x.S + 8) (a := q)
      (by rw [toNat_sub hrsp.1]; exact hq.1) (by rw [toNat_sub hrsp.1]; omega)
    exact hk1 _ (h.stk.2.2 o ho)
  have hl0 := hl 0 (by omega)
  have hl7 := hl 7 (by omega)
  rw [toNat_off wl (by omega)] at hl0 hl7
  have sc : ∀ q, scratch st1.data rt.budget q ↔ (g jl).toNat - rt.budget ≤ q.toNat ∧ q.toNat < (g jl).toNat := fun q ↦ by
    unfold scratch
    rw [r1, inRange_iff (by rw [toNat_sub (by omega)]; omega), toNat_sub (by omega)]
    omega
  have scR : ∀ q, scratchRet st1.data rt.budget q ↔ (g jl).toNat - rt.budget ≤ q.toNat ∧ q.toNat < (g jl).toNat + 8 := fun q ↦ by
    unfold scratchRet
    rw [r1, inRange_iff (by rw [toNat_sub (by omega)]; omega), toNat_sub (by omega)]
    omega
  have scIn : ∀ q, scratchRet st1.data rt.budget q → scratchRet x.m0 x.S q := fun q hq ↦ by
    have := (scR q).1 hq
    exact (h.scrR q).2 (by omega)
  have dSc : ∀ q, InRange e N q → scratch x.m0 x.S q := fun q hq ↦ by
    have := (inRange_iff we).1 hq
    exact (h.scr _).2 (by omega)
  have stk : ∀ n ≤ rt.budget, StackOk st1.data n := fun n hn ↦ by
    refine ⟨by rw [r1]; omega, by rw [r1]; omega, fun i hi ↦ hmap _ (scIn _ ((scR _).2 ?_))⟩
    have e : (g jl - BitVec.ofNat 64 n).toNat = (g jl).toNat - n := toNat_sub (by omega)
    rw [r1, toNat_off (n := n + 8) (by unfold NoWrap; omega) hi, e]; omega
  have hpre : MemsetPre st1.data := by
    refine ⟨stk 0 (Nat.zero_le _), ?_, ?_, ?_⟩
    · rw [hrdi, hrdx]
      exact fun i hi ↦ hmap _ (LibcWitness.scratch_scratchRet (dSc _ ((inRange_iff we).2 (by rw [toNat_off we hi]; omega))))
    · rw [hrdi, hrdx]; exact we
    · rw [hrdi, hrdx, r1]; unfold Apart; omega
  have hdf : CallRule st1.data := ⟨by rw [r1]; exact h16, hm.df.trans hP.df⟩
  obtain ⟨hpc1, hret⟩ := hpc
  obtain ⟨d1, pc1⟩ := st1
  simp only at hpc1
  subst hpc1
  refine .step _ (RetOf (fun m m' ↦ UpToScratch rt.budget MemsetPost m m' ∧ m'.df = false) d1) (hms _ _ (.inr (.inr (.inl ⟨rt.budget, Nat.le_refl _, rfl, hpre,
    stk _ (Nat.le_refl _), .loose hdf, fun q hq ↦ .inr (.inr (scIn q hq)), fun q hq ↦ .inr ?_, fun _ h ↦ h⟩)))) fun st2 ⟨hpc2, hsp2, hq2⟩ ↦ .done _ ?_
  · rcases hq with hq | hq
    · simp only [hrdi, hrdx] at hq
      exact LibcWitness.scratch_scratchRet (dSc q hq)
    · exact scIn q (LibcWitness.scratch_scratchRet hq)
  have eff : ∀ m2 : MachineData, (UpToScratch rt.budget MemsetPost d1 m2 ∧ m2.df = false) →
      (SameOutside d1.dmem m2.dmem fun q ↦ InRange e N q ∨ scratch d1 rt.budget q) ∧
        (∀ r, calleeSaved r = true → m2.regs.get64 r = d1.regs.get64 r) ∧ Kept d1.dmem m2.dmem ∧ m2.df = false := by
    rintro m2 ⟨⟨⟨d, ⟨-, hby, hso, hsaved⟩, hsc⟩, hkept⟩, hdf⟩
    rw [hrdi, hrdx] at hso
    exact ⟨fun q hq ↦ (hsc q fun hs ↦ hq (.inr hs)).trans (hso q fun ho ↦ hq (.inl ho)), hsaved.1, hkept, hdf⟩
  have hpc2' : st2.pc = Host.addrOf (k + i) := by
    rw [hpc2, hret]
  refine At2.call_result (σ := []) (res := []) (resM := []) (H' := noH) (P' := fun g d ↦ PB x L.N G dT a b Q g d ∧ M g d.dmem)
    (Rc := fun q ↦ InRange e N q ∨ scratch d1 rt.budget q) (Qc := fun m m' ↦ UpToScratch rt.budget MemsetPost m m' ∧ m'.df = false) hA hm hi hok hpc2' hsp2 hq2 fun st2 hq ↦ ?_
  obtain ⟨e1, e3, e4, e5⟩ := eff _ hq
  have eg : gC [] [] [] (A.envAt k g st.data) st2.data = g := funext fun _ ↦ rfl
  rw [eg]
  have low : ∀ q, InLim (A.envAt k g st.data) ((0, 0, L.F) :: ownLim L rx [(jl, nl)]) q →
      scratch x.m0 x.S q ∧ ((g jl).toNat + nl ≤ q.toNat → ¬ q.toNat + L.F < (rspOf x.m0).toNat) := fun q hn ↦ by
    rcases lim_own h hsA hA.fixed hn with hn | ⟨p, hp, i, hi, rfl⟩
    · refine ⟨hn.1, fun _ ↦ ?_⟩
      obtain ⟨p, hp, bb, sz, hb, h1, h2⟩ := hn.2
      obtain rfl := List.mem_singleton.mp hp
      have hb0 : (A.regions g)[0]? = some (g 17, L.F + 8) := by rw [Cut.regions_get, hsA.rs]; rfl
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb0.symm.trans hb))
      have := h.fb hA.fixed
      simp only at h1; omega
    · obtain rfl := List.mem_singleton.mp hp
      have hi : i < nl := hi
      have h1 := hl i hi
      have h2 := toNat_off wl hi
      exact ⟨(h.scr (g jl + BitVec.ofNat 64 i)).2 ⟨h1.1, by omega⟩, fun (hq : _ ≤ (g jl + BitVec.ofNat 64 i).toNat) ↦ by omega⟩
  have hsw := hm.sameOutside_within hA.wf hlim
  have hg : x.J.Grown x.m0 x.S b b st.data.dmem st2.data.dmem := by
    refine grown_frame _ (fun q hq ↦ (e1 q fun hn ↦ hq ?_).trans (hsw q fun hn ↦ hq (low q hn).1)) fun q hq ↦ e4 q (hm.kept_ro hA.wf q hq)
    rcases hn with hn | hn
    · exact dSc q hn
    · have := (sc q).1 hn
      exact (h.scr q).2 (by omega)
  have hinv : x.J.ChunkInv st2.data.dmem := hg.inv h.ok hP.inv h.off hP.bn
  refine ⟨⟨e1.mono fun q hq ↦ .inr (.inl hq), fun q hq ↦ .inl (.inr ?_), fun r bb n hb i hi hs ↦ ?_, e4, e3⟩, fun c hc ↦ absurd hc List.not_mem_nil,
    fresh2_none (by rw [hsA.rs, hsB.rs]), hal _, hbd _, fun q hq ↦ ?_,
    ⟨⟨e5, hP.con, hP.ab, hP.bn, hP.inv0, hinv, hP.grown.trans h.ok hP.inv0 h.off hg hP.ab (Nat.le_refl _) hP.bn, hP.q⟩,
      hM _ fun q h1 h2 h3 ↦ (e1 q fun hn ↦ ?_).trans (hsw q fun hn ↦ (low q hn).2 h1 h2)⟩⟩
  · rcases hq with hq | hq
    · have := (inRange_iff we).1 hq
      omega
    · have := (sc q).1 hq
      omega
  · have hs : ((g jl).toNat + nl ≤ (bb + BitVec.ofNat 64 i).toNat ∧ (bb + BitVec.ofNat 64 i).toNat + L.F < (rspOf x.m0).toNat) ∨ (bb + BitVec.ofNat 64 i).toNat < (g jl).toNat := by
      rcases hs with hs | hs
      · have := (inRange_iff we).1 hs; omega
      · exact .inr ((sc _).1 hs).2
    have hsS : scratchRet x.m0 x.S (bb + BitVec.ofNat 64 i) := by
      rename_i hs0
      rcases hs0 with hs0 | hs0
      · exact LibcWitness.scratch_scratchRet (dSc _ hs0)
      · exact scIn _ (LibcWitness.scratch_scratchRet hs0)
    rcases hsA.regions (g := g) hb with ⟨-, -, -, rfl, rfl⟩ | ⟨-, -, -, p, hp, rfl, rfl⟩ | ⟨j, -, -, -, p, hp, rfl, rfl⟩
    · have := (h.frameB hA.fixed hi).2
      have := h.fb hA.fixed
      omega
    · have hR := (regs_of hC hP.con hx hst.own).ro p hp
      exact h.off _ hsS (.inl (hR.2.2 i hi))
    · obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hp)
      have hw := toNat_off wl hi
      simp only at hw hi hs
      omega
  · rcases hq with hq | hq
    · have cov : ∀ {q}, InLim (A.envAt k g st.data) [(0, 0, L.F)] q → InLim (B.envAt k g st2.data) B.dirty q := fun hq ↦
        covered_all (σ := []) (ex := []) (g' := g) (fun _ _ ↦ rfl) (l := [(0, 0, L.F)]) (by simp [hcv]) hq
      rw [hsA.dirty] at hq
      simp only [List.append_nil] at hq
      rcases inLim_append.mp hq with hq | hq
      · exact .inl (cov hq)
      · rcases lim_own h hsA hA.fixed hq with hq | ⟨p, hp, i, hi, rfl⟩
        · exact .inl (cov hq.2)
        · exact .inr (.inr (.inl (.inr ((hst.1 p hp).2.2 i hi))))
    · exact hq.elim
  · rcases hn with hn | hn
    · exact h3 hn
    · have := (sc q).1 hn
      omega

end

end ProverX64V3Clmul.Whir.ChunkWalk
