module

public import ProverX64V3Clmul.Whir.FnWalk.Kit
public import Elf.X64.Sym.Cfg.Call2

/-!
# A function's walk: a call of `memcpy`

`memcpyL`: a cut whose walk calls `memcpy`, RSP at the frame's base, to write the bytes of an own region. The callee's stack is the function's, below the frame.
What the cut after it says of memory follows from the copied bytes and from all others, which are as they were at the call.
-/

namespace ProverX64V3Clmul.Whir.FnWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Whir.ChunkWalk (toNat_sub toNat_off noH toNat_ofNat_of)

@[expose] public section

/-- **The check of the call**, from the walk's state `S` at the call to the cut `B` after it; own region `i` of `n` bytes is written. -/
def copyOk (L : Lay) (rx : List (Nat × Nat)) (i n : Nat) (A B : Cut2) (S : SState) : Bool :=
  callOk2 [] [] [] A B A.rs.length S [(0, 0, L.F)] [((L.ro ++ rx).length + 1 + i, 0, n)] [] && covered [] [] A B (0, 0, L.F) &&
    S.reg .rsp == some (.ptr 0 0)

end

public section

variable [Host] {x : Fx} {L : Lay} {k : Nat} {A B : Cut2} {rx own : List (Nat × Nat)} {G : Nat → BitVec 64}
  {P M : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {tr : MachineState → (MachineState → Prop) → Prop} {rt : Runtime}

theorem memcpyL (h : Ok L.F x) (hC : ConOk x L G) (hmc : ∀ s P, MemCallIn rt.loose x.Rd x.Wr s P → tr s P) (hS : L.F + rt.budget ≤ x.S)
    (h16 : (g 17).toNat % 16 = 8) (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G P) g st) (hsA : Shape L rx own A) (hsB : Shape L rx own B)
    (hx : ∀ p ∈ rx, Reg x.Fix (g p.1) p.2) (ho : OwnOk x own g) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" i)) (hi : B.i = i) {r : Nat} {p : Nat × Nat} (hp : own[r]? = some p)
    (hok : copyOk L rx r p.2 A B S = true) {n : Nat} {dst src : BitVec 64} (e1 : reg st1.data .rdi = dst) (e2 : reg st1.data .rsi = src)
    (e3 : (reg st1.data .rdx).toNat = n) (hd : ∀ i < n, InRange (g p.1) p.2 (dst + BitVec.ofNat 64 i)) (hdw : NoWrap dst n) (hsw : NoWrap src n)
    (hsR : ∀ i < n, x.Fix (src + BitVec.ofNat 64 i) ∨ x.Own (src + BitVec.ofNat 64 i)) (hap : Apart dst n src n)
    (h0 : n = 0 → dst.toNat ≤ (g 17).toNat ∨ (g 17).toNat + 8 ≤ dst.toNat)
    (hal : ∀ d, ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ d, ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g d)).toNat < q.2)
    (hM : ∀ d, (∀ i < n, d.get? (dst + BitVec.ofNat 64 i) = st.data.dmem.get? (src + BitVec.ofNat 64 i)) →
      (∀ q, ¬ scratch x.m0 x.S q → ¬ InRange dst n q → d.get? q = st.data.dmem.get? q) → M g d) :
    Eventually tr (fun st2 ↦ At2 k x.m0 L.F (x.Out L.F) noH B (PB x L.N G M) g st2) st1 := by
  simp only [copyOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hok, hcv⟩, rsp⟩ := hok
  have hrsp := h.rsp
  have hfb := h.fb hA.fixed
  have hP := hA.p
  have hlim : writesWithin S [(0, 0, L.F)] = true := by
    have := hok
    unfold callOk2 at this
    simp only [Bool.and_eq_true] at this
    exact this.1.1.1.1.2
  have hrs : A.rs.length = (L.ro ++ rx).length + 1 + own.length := by rw [hsA.rs]; simp; omega
  have b0 : (A.envAt k g st.data).base 0 = g 17 := Env.base_eq (env := A.envAt k g st.data) (n := L.F + 8) (by
    show (A.regions g)[0]? = _; rw [Cut.regions_get, hsA.rs]; rfl)
  have r1 : rspOf st1.data = g 17 := ((hm.regs _ _ rsp).trans (BitVec.add_zero _)).trans b0
  have hsame : ∀ q, ¬ scratch x.m0 x.S q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    hm.sameOutside_within hA.wf hlim q fun hl ↦ hq (h.limF hsA hA.fixed hl)
  have hk0 := hm.kept_ro hA.wf
  have hk1 : Kept x.m0.dmem st1.data.dmem := fun q hq ↦ hk0 q (hA.kept q hq)
  obtain ⟨wp, hp0, hpO⟩ := ho.reg p (List.mem_of_getElem? hp)
  have dOwn : ∀ q, InRange dst n q → x.Own q ∧ InRange (g p.1) p.2 q := fun q hq ↦ by
    have := (inRange_iff hdw).1 hq
    obtain ⟨i, hi, rfl⟩ := addr_of_range this.1 this.2
    have h1 := hd i hi
    have := (inRange_iff wp).1 h1
    obtain ⟨j, hj, e⟩ := addr_of_range this.1 this.2
    exact ⟨by rw [e]; exact hpO j hj, h1⟩
  have nsc : ∀ q, x.Fix q ∨ x.Own q → ¬ scratchRet x.m0 x.S q := fun q hq hs ↦ hq.elim (h.off q hs).1 (h.off q hs).2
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
  have stk : ∀ n ≤ rt.budget, StackOk st1.data n := fun n hn ↦ by
    refine ⟨by rw [r1]; omega, by rw [r1]; omega, fun i hi ↦ hmap _ (scIn _ ((scR _).2 ?_))⟩
    have e : (g 17 - BitVec.ofNat 64 n).toNat = (g 17).toNat - n := toNat_sub (by omega)
    rw [r1, toNat_off (n := n + 8) (by unfold NoWrap; omega) hi, e]; omega
  have offS : ∀ i < n, (dst + BitVec.ofNat 64 i).toNat < (rspOf x.m0).toNat - x.S ∨ (rspOf x.m0).toNat + 8 ≤ (dst + BitVec.ofNat 64 i).toNat := fun i hi ↦ by
    have := nsc _ (.inr (dOwn _ (inAt hdw hi)).1)
    rw [h.scrR] at this; omega
  have hpre : MemcpyPre st1.data := by
    refine ⟨stk 0 (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e1, e3]; exact fun i hi ↦ mO _ (.inr (dOwn _ (inAt hdw hi)).1)
    · rw [e2, e3]; exact fun i hi ↦ mO _ (hsR i hi)
    · rw [e1, e3]; exact hdw
    · rw [e2, e3]; exact hsw
    · rw [e1, e2, e3]; exact hap
    · rw [e1, e3, r1]
      unfold Apart
      rcases Nat.eq_zero_or_pos n with hn | hn
      · have := h0 hn; omega
      by_cases hc : (g 17).toNat + 8 ≤ dst.toNat
      · exact .inr hc
      · refine .inl ?_
        have h1 := offS 0 hn
        rw [toNat_off hdw hn] at h1
        refine Classical.byContradiction fun hcc ↦ ?_
        have := offS ((rspOf x.m0).toNat - x.S - dst.toNat) (by omega)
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
      have := (inRange_iff hsw).1 hq
      obtain ⟨i, hi, rfl⟩ := addr_of_range this.1 this.2
      exact (hsR i hi).imp_right .inl
    · exact .inr (.inr (scIn q hq))
  · rcases hq with hq | hq
    · simp only [e1, e3] at hq
      exact .inl (dOwn q hq).1
    · exact .inr (scIn q (LibcWitness.scratch_scratchRet hq))
  have eff : ∀ m2 : MachineData, (UpToScratch rt.budget MemcpyPost d1 m2 ∧ m2.df = false) →
      (SameOutside d1.dmem m2.dmem fun q ↦ InRange dst n q ∨ scratch d1 rt.budget q) ∧
        (∀ i < n, m2.dmem.get? (dst + BitVec.ofNat 64 i) = d1.dmem.get? (src + BitVec.ofNat 64 i)) ∧
        (∀ r, calleeSaved r = true → m2.regs.get64 r = d1.regs.get64 r) ∧ Kept d1.dmem m2.dmem ∧ m2.df = false := by
    rintro m2 ⟨⟨⟨d, ⟨-, hby, hso, hsaved⟩, hsc⟩, hkept⟩, hdf⟩
    rw [e1, e2, e3] at hby
    rw [e1, e3] at hso
    refine ⟨fun q hq ↦ (hsc q fun hs ↦ hq (.inr hs)).trans (hso q fun ho ↦ hq (.inl ho)), fun i hi ↦ ?_, hsaved.1, hkept, hdf⟩
    have hns : ¬ scratch d1 rt.budget (dst + BitVec.ofNat 64 i) := fun hs ↦
      nsc _ (.inr (dOwn _ (inAt hdw hi)).1) (scIn _ (LibcWitness.scratch_scratchRet hs))
    have hl : (NativeRustcX64.bytesOf d1.dmem src n).length = n := by simp [NativeRustcX64.bytesOf]
    have := hby i (by rw [hl]; exact hi)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (mO _ (hsR i hi))
    rw [(hsc _ hns).trans this, hb]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    rw [hb]; rfl
  have hpc2' : st2.pc = Host.addrOf (k + i) := by rw [hpc2, hret]
  refine At2.call_result (σ := []) (res := []) (resM := []) (H' := noH) (P' := PB x L.N G M)
    (Rc := fun q ↦ scratch d1 rt.budget q) (Qc := fun m m' ↦ UpToScratch rt.budget MemcpyPost m m' ∧ m'.df = false) hA hm hi hok hpc2' hsp2 hq2 fun st2 hq ↦ ?_
  obtain ⟨f1, f2, f3, f4, f5⟩ := eff _ hq
  have eg : gC [] [] [] (A.envAt k g st.data) st2.data = g := funext fun _ ↦ rfl
  rw [eg]
  have hsm : ∀ q, ¬ scratch x.m0 x.S q → ¬ InRange dst n q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 ↦
    (f1 q fun hn ↦ hn.elim h2 fun hs ↦ h1 ((h.scr q).2 (by have := (sc q).1 hs; omega))).trans (hsame q h1)
  have nS : ∀ q, x.Fix q ∨ x.Own q → ¬ scratch x.m0 x.S q := fun q hq hs ↦ nsc q hq (LibcWitness.scratch_scratchRet hs)
  refine ⟨⟨f1.mono fun q hq ↦ ?_, fun q hq ↦ .inl (.inr ?_), fun r' bb n' hb i hi hs ↦ ?_, f4, f3⟩, fun c hc ↦ absurd hc List.not_mem_nil,
    fresh2_none (by rw [hsA.rs, hsB.rs]), hal _, hbd _, fun q hq ↦ ?_,
    ⟨f5, hP.con, fun q hq ↦ (hsm q (nS q (.inl hq)) fun hi ↦ h.apart q hq (dOwn q hi).1).trans (hP.fix q hq),
      fun q hq ↦ f4 q (mO q (.inr hq)), hM _ (fun i hi ↦ (f2 i hi).trans (hsame _ (nS _ (hsR i hi)))) hsm⟩⟩
  · rcases hq with hq | hq
    · have := (inRange_iff wp).1 (dOwn q hq).2
      exact .inl ⟨_, List.mem_singleton_self _, g p.1, p.2, hsA.own_get hp g, by simpa using this⟩
    · exact .inr (.inl hq)
  · have := (sc q).1 hq
    omega
  · have hs := (sc _).1 hs
    rcases hsA.regions (g := g) hb with ⟨-, -, -, rfl, rfl⟩ | ⟨-, -, -, p', hp', rfl, rfl⟩ | ⟨j, p', -, -, -, hp', rfl, rfl⟩
    · have := (h.frameB hA.fixed hi).2
      omega
    · have hR := (regs_of hC hP.con hx ho).ro p' hp'
      exact (h.off _ ((h.scrR _).2 (by omega))).1 (hR.2.2 i hi)
    · exact (h.off _ ((h.scrR _).2 (by omega))).2 ((ho.reg p' (List.mem_of_getElem? hp')).2.2 i hi)
  · rcases hq with hq | hq
    · rw [hsA.dirty] at hq
      rcases inLim_append.mp hq with hq | hq
      · exact .inl (covered_all (σ := []) (ex := []) (g' := g) (fun _ _ ↦ rfl) (l := [(0, 0, L.F), (0, 0, L.F)]) (by simp [hcv]) hq)
      · obtain ⟨p', hp', bb, sz, hb, h1, h2⟩ := hq
        obtain rfl := List.mem_singleton.mp hp'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((hsA.own_get hp g).symm.trans hb))
        obtain ⟨o, ho, rfl⟩ := addr_of_range (b := g p.1) (a := q) (n := p.2) (by simpa using h1) (by simpa using h2)
        exact .inr (.inr (.inl (.inl (hpO o ho))))
    · exact hq.elim

end

end ProverX64V3Clmul.Whir.FnWalk
