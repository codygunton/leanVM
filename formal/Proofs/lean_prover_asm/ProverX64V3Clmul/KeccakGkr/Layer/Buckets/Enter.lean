module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.EnterWalks
public import ProverAsm.Runtime.ClaimAlloc
public import ProverAsm.Runtime.X64.ClaimEnds
import ProverAsm.Runtime.LibcWitness.Pool
import ProverAsm.Heavy

/-!
# The claim's entry (x86-64)

`Cl`: what a claim's entry state gives, for the bytes `R` that it reads and `W` that it writes. `frm`: its frame's base. `Pm`: the memory of the claim before its tasks: `R`, `W` and
the runtime's GOT slots are as at the entry, the saved registers and the return address are in the stack. `Cl.run`: a walk of the code on regions that the claim may access.

- `Cl.enter` (`0 → 20`): up to the call of `__tls_get_addr`. `Bd`: a state of the code between the calls; `Cl.back`: the one after a call.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.ProverPartClosure1
open ProverAsm.Runtime hiding Conf Placed
open ProverAsm.Runtime.X64 (Conf)
open ProverX64V3Clmul.KeccakGkr.FoldGroup (walk_dfR)
open ProverX64V3Clmul.KeccakGkr.Skip (wordAt)
open ProverX64V3Clmul.Hints.FindProof (load_eq_wordOf)

@[expose] public section

/-- **The frame's base**: RSP after the prologue, `32`-aligned. -/
def frm (m0 : MachineData) : BitVec 64 := ((rspOf m0 - 48#64) &&& BitVec.ofNat 64 18446744073709551584) - 10752#64

/-- **What the claim's entry gives.** -/
structure Cl [Host] (rt : Runtime) (S S' : Nat) (R W : BitVec 64 → Prop) (m0 : MachineData) : Prop where
  stack : StackOk m0 S
  room : partFrame + S' ≤ S
  budget : rt.budget ≤ S'
  rule : CallRule m0
  off : ∀ q, R q ∨ W q ∨ HeapGot q → ¬ scratchRet m0 S q
  got : ∀ l ∈ runtimeSyms, WordAt m0.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧ NoWrap (gotAddr l) 8

/-- **The claim's memory before its tasks.** -/
structure Pm [Kraken.Labels] (S : Nat) (R W : BitVec 64 → Prop) (m0 : MachineData) (d : DataMem) : Prop where
  stk : ∀ q, scratchRet m0 S q → (d.get? q).isSome
  fix : ∀ q, R q ∨ W q ∨ HeapGot q → d.get? q = m0.dmem.get? q
  top : ∀ p ∈ savedW, WordAt d (rspOf m0 - 48#64 + BitVec.ofNat 64 p.1) 8 (reg m0 p.2).toNat
  ret : ∀ i < 8, d.get? (rspOf m0 + BitVec.ofNat 64 i) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 i)

/-- The frame and the callees' stack. -/
def Lo (S' : Nat) (m0 : MachineData) (q : BitVec 64) : Prop := (frm m0).toNat - 8 - S' ≤ q.toNat ∧ q.toNat < (frm m0).toNat + 10752

/-- A walk's environment on the regions `rs`, those of `ro` only read. -/
def gE [Kraken.Labels] (m : MachineData) (rs : List (BitVec 64 × Nat)) (ro : List Nat) (ret : BitVec 64) : Env :=
  { Env.ofMachine m rs (fun _ ↦ 0) ret with roRegions := ro }

/-- A region that the claim may access from `st`: region `i` of `rs`. -/
structure RgOk [Host] (S : Nat) (R W : BitVec 64 → Prop) (m0 : MachineData) (bs : List (BitVec 64 × Nat)) (d : DataMem) (rs : List (BitVec 64 × Nat)) (ro : List Nat)
    (i : Nat) (r : BitVec 64 × Nat) : Prop where
  map : Mapped d r.1 r.2
  nw : NoWrap r.1 r.2
  rd : ∀ j < r.2, AllocRd S R W m0 bs (r.1 + BitVec.ofNat 64 j)
  wr : i ∈ ro ∨ (∀ j < r.2, AllocWr S W m0 bs (r.1 + BitVec.ofNat 64 j)) ∧ ∀ i' r', i' ≠ i → rs[i']? = some r' → Apart r.1 r.2 r'.1 r'.2

/-- A region of the claim's own bytes. -/
structure Own [Host] (R W : BitVec 64 → Prop) (d : DataMem) (r : BitVec 64 × Nat) : Prop where
  pos : 0 < r.2
  map : Mapped d r.1 r.2
  nw : NoWrap r.1 r.2
  mem : ∀ j < r.2, R (r.1 + BitVec.ofNat 64 j) ∨ W (r.1 + BitVec.ofNat 64 j) ∨ HeapGot (r.1 + BitVec.ofNat 64 j)

/-- **Between the calls**, at directive `i`. -/
structure Bd [Host] (S k : Nat) (R W : BitVec 64 → Prop) (m0 : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  rsp : rspOf st.data = frm m0
  df : st.data.df = false
  rbp : reg st.data .rbp = rspOf m0 - 8#64
  r12 : reg st.data .r12 = reg m0 .rdx
  r14 : reg st.data .r14 = reg m0 .rsi
  pm : Pm S R W m0 st.data.dmem

/-- **At a call**, `i` the directive after it. -/
structure Ca [Host] (S k : Nat) (R W : BitVec 64 → Prop) (m0 : MachineData) (i : Nat) (st : MachineState) : Prop where
  ret : retOf st.data = Host.addrOf (k + i)
  rsp : rspOf st.data = frm m0 - 8#64
  df : st.data.df = false
  rbp : reg st.data .rbp = rspOf m0 - 8#64
  r12 : reg st.data .r12 = reg m0 .rdx
  r14 : reg st.data .r14 = reg m0 .rsi
  pm : Pm S R W m0 st.data.dmem

end

public section

section
variable [Host] {rt : Runtime} {S S' k : Nat} {R W : BitVec 64 → Prop} {m0 : MachineData} {bs : List (BitVec 64 × Nat)}

omit [Host] in
theorem gE_base [Kraken.Labels] {m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} {r : Nat} {a : BitVec 64} {n : Nat} (h : rs[r]? = some (a, n)) :
    (gE m rs ro ret).base r = a := Env.base_eq (n := n) h

omit [Host] in
/-- A load of a walk, as the word in memory. -/
theorem gE_ld [Kraken.Labels] {m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} {r o : Nat} {a : BitVec 64} {n : Nat} (h : rs[r]? = some (a, n)) :
    (Sym.load r o 8).eval (gE m rs ro ret) = wordAt m.dmem (a + BitVec.ofNat 64 o) := by
  rw [Sym.eval, load_eq_wordOf, gE_base h]
  rfl

namespace Cl
variable (c : Cl rt S S' R W m0)
include c

/-- **Where the frame lies.** -/
theorem geo : (frm m0).toNat % 32 = 0 ∧ S' + 8 ≤ (frm m0).toNat ∧ (frm m0).toNat + 10808 ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat ≤ (frm m0).toNat + 10824 ∧
    (rspOf m0).toNat + 8 ≤ 2 ^ 64 ∧ S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat - S + 8 + S' ≤ (frm m0).toNat := by
  obtain ⟨h1, h2, -⟩ := c.stack
  have h3 := c.room
  have h4 := c.rule.align
  have h3 : 10832 + S' ≤ S := h3
  have hf : (frm m0).toNat = (rspOf m0).toNat - 48 - ((rspOf m0).toNat - 48) % 32 - 10752 := by
    have e : ∀ x : BitVec 64, (x &&& BitVec.ofNat 64 18446744073709551584).toNat = x.toNat - x.toNat % 32 := fun x ↦ by
      have : x &&& BitVec.ofNat 64 18446744073709551584 = x - (x &&& 31#64) := by bv_decide
      rw [this, BitVec.toNat_sub_of_le (by bv_decide)]
      rw [BitVec.toNat_and]
      show x.toNat - (x.toNat &&& 31) = _
      rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have e48 : (rspOf m0 - 48#64).toNat = (rspOf m0).toNat - 48 := by bv_omega
    unfold frm
    have h5 := e (rspOf m0 - 48#64)
    rw [e48] at h5
    rw [BitVec.toNat_sub, h5]
    simp only [BitVec.toNat_ofNat]
    omega
  omega

theorem stk_iff {q : BitVec 64} : scratchRet m0 S q ↔ (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8 := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := c.geo
  rw [KeccakGkr.scratchRet_iff (by omega) (by omega)]

theorem lo_stk {q : BitVec 64} (h : Lo S' m0 q) : scratchRet m0 S q := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := c.geo
  unfold Lo at h
  rw [c.stk_iff]
  omega

theorem stk0 {q : BitVec 64} (h : scratchRet m0 S q) : (m0.dmem.get? q).isSome := by
  obtain ⟨h1, h2, h3⟩ := c.stack
  have h' := c.stk_iff.1 h
  have e : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := KeccakGkr.toNat_sub_of_le h1
  obtain ⟨j, hj, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := q) (n := S + 8) (by omega) (by omega)
  exact h3 j hj

/-- **The memory across a change** of the frame and the callees' stack. -/
theorem step {d d' : DataMem} (h : Pm S R W m0 d) (hs : SameOutside d d' (Lo S' m0)) (hk : Kept d d') : Pm S R W m0 d' := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := c.geo
  have hi : ∀ i < 56, d'.get? (rspOf m0 - 48#64 + BitVec.ofNat 64 i) = d.get? (rspOf m0 - 48#64 + BitVec.ofNat 64 i) := fun i hi ↦ hs _ fun h ↦ by
    unfold Lo at h
    have e48 : (rspOf m0 - 48#64).toNat = (rspOf m0).toNat - 48 := by bv_omega
    rw [Sym.toNat_add_ofNat _ _ (by omega), e48] at h
    omega
  refine ⟨fun q hq ↦ hk q (h.stk q hq), fun q hq ↦ (hs q fun hl ↦ c.off q hq (c.lo_stk hl)).trans (h.fix q hq), fun p hp ↦ (h.top p hp).of_agree fun i hi' ↦ ?_, fun i hi' ↦ ?_⟩
  · have : p.1 ≤ 40 := by revert p; decide
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hi _ (by omega)
  · have := hi (48 + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
    exact this.trans (h.ret i hi')

omit c in
/-- The memory seen in another one that agrees on the claim's bytes. -/
theorem agree {d d' : DataMem} (h : Pm S R W m0 d) (ha : ∀ q, AllocRd S R W m0 bs q → d'.get? q = d.get? q) (ht : ∀ i < 56, scratchRet m0 S (rspOf m0 - 48#64 + BitVec.ofNat 64 i)) :
    Pm S R W m0 d' := by
  refine ⟨fun q hq ↦ by rw [ha q (.inr (.inr (.inl hq)))]; exact h.stk q hq, fun q hq ↦ (ha q ?_).trans (h.fix q hq), fun p hp ↦ (h.top p hp).of_agree fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · exact hq.elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inr (.inl h)))
  · have : p.1 ≤ 40 := by revert p; decide
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ha _ (.inr (.inr (.inl (ht _ (by omega)))))
  · have := ht (48 + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
    exact (ha _ (.inr (.inr (.inl this)))).trans (h.ret i hi)

theorem push_stk {i : Nat} (hi : i < 56) : scratchRet m0 S (rspOf m0 - 48#64 + BitVec.ofNat 64 i) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := c.geo
  have e48 : (rspOf m0 - 48#64).toNat = (rspOf m0).toNat - 48 := by bv_omega
  rw [c.stk_iff, Sym.toNat_add_ofNat _ _ (by omega), e48]
  omega

/-- What a segment that changed only the frame has run. -/
theorem ran {d d' : DataMem} (hs : SameOutside d d' (Lo S' m0)) (hk : Kept d d') : Ran S W m0 bs d d' := ⟨hs.mono fun _ h ↦ .inr (.inl (c.lo_stk h)), hk⟩

omit c in
/-- **A walk of the code**, by any steps `tr` that take its instructions. -/
theorem runL {tr : MachineState → (MachineState → Prop) → Prop} (hl : FoldGroup.Lift tr (AllocRd S R W m0 bs) (AllocWr S W m0 bs)) (hp : Placed code k) {st : MachineState} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} (hr : ∀ i r, rs[i]? = some r → RgOk S R W m0 bs st.data.dmem rs ro i r)
    {cuts : List Nat} {i : Nat} {S0 : SState} {lv : List Leaf} (hw : Sym.run code jumps cuts i S0 = some lv) (hpc : st.pc = Host.addrOf (k + i)) (hm : Match (gE st.data rs ro ret) S0 st.data)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk (gE st.data rs ro ret) k) {P : MachineState → Prop}
    (cont : (gE st.data rs ro ret).WFRo → ∀ lf ∈ lv, ∀ st1, Match (gE st.data rs ro ret) lf.S st1.data → CondsOk (gE st.data rs ro ret) lf.conds → lf.stop.Ok (gE st.data rs ro ret) k st1 →
      st1.data.df = st.data.df → Eventually tr P st1) :
    Eventually tr P st := by
  have hwf : (gE st.data rs ro ret).WFRo := ⟨fun i b n h ↦ (hr i _ h).nw, fun i b n h ↦ (hr i _ h).map, fun i i' b b' n n' hro hne h h' ↦ ((hr i _ h).wr.resolve_left hro).2 i' _ (Ne.symm hne) h'⟩
  have hin : EnvIn (AllocRd S R W m0 bs) (AllocWr S W m0 bs) (gE st.data rs ro ret) := fun i b n h j hj ↦ ⟨(hr i _ h).rd j hj, fun hro ↦ ((hr i _ h).wr.resolve_left hro).1 j hj⟩
  exact eventually_trans _ _ _ _ (walk_dfR hp hl hw hwf hin hret hpc hm) fun st1 ⟨lf, hlf, ⟨h1, h2, h3⟩, h4⟩ ↦ cont hwf lf hlf st1 h1 h2 h3 h4

omit c in
/-- **A walk of the code.** -/
theorem run (hp : Placed code k) {st : MachineState} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} (hr : ∀ i r, rs[i]? = some r → RgOk S R W m0 bs st.data.dmem rs ro i r)
    {cuts : List Nat} {i : Nat} {S0 : SState} {lv : List Leaf} (hw : Sym.run code jumps cuts i S0 = some lv) (hpc : st.pc = Host.addrOf (k + i)) (hm : Match (gE st.data rs ro ret) S0 st.data)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk (gE st.data rs ro ret) k) {P : MachineState → Prop}
    (cont : (gE st.data rs ro ret).WFRo → ∀ lf ∈ lv, ∀ st1, Match (gE st.data rs ro ret) lf.S st1.data → CondsOk (gE st.data rs ro ret) lf.conds → lf.stop.Ok (gE st.data rs ro ret) k st1 →
      st1.data.df = st.data.df → Eventually (Conf.claim rt (AllocRd S R W m0 bs) (AllocWr S W m0 bs)).tr P st1) :
    Eventually (Conf.claim rt (AllocRd S R W m0 bs) (AllocWr S W m0 bs)).tr P st :=
  runL (fun s P h ↦ (Conf.claim rt (AllocRd S R W m0 bs) (AllocWr S W m0 bs)).lift s P h) hp hr hw hpc hm hret cont

/-- **The regions of a walk**: the frame with the word below it, and regions of the claim's own bytes. -/
theorem regs {d : DataMem} (pm : Pm S R W m0 d) {rs : List (BitVec 64 × Nat)} (hrs : ∀ r ∈ rs, Own R W d r) :
    ∀ i r, ((frm m0 - 8#64, 10760) :: rs)[i]? = some r → RgOk S R W m0 bs d ((frm m0 - 8#64, 10760) :: rs) (List.range' 1 rs.length) i r := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := c.geo
  have e8 : (frm m0 - 8#64).toNat = (frm m0).toNat - 8 := by bv_omega
  have hin : ∀ j < 10760, scratchRet m0 S (frm m0 - 8#64 + BitVec.ofNat 64 j) := fun j hj ↦ by
    rw [c.stk_iff, Sym.toNat_add_ofNat _ _ (by omega), e8]; omega
  intro i r h
  rcases i with _ | i
  · obtain rfl : (frm m0 - 8#64, 10760) = r := Option.some.inj h
    refine ⟨fun j hj ↦ pm.stk _ (hin j hj), by show _ + _ ≤ _; rw [e8]; show _ + 10760 ≤ _; omega, fun j hj ↦ .inr (.inr (.inl (hin j hj))), .inr ⟨fun j hj ↦ .inr (.inl (hin j hj)), fun i' r' hne h' ↦ ?_⟩⟩
    rcases i' with _ | i'
    · exact absurd rfl hne
    · have ho := hrs r' (List.mem_of_getElem? h')
      refine FoldGroup.apart_of_outside (show 0 < 10760 by decide) ho.pos (by rw [e8]; show _ + 10760 ≤ _; omega) fun j hj hx ↦ c.off _ (ho.mem j hj) ?_
      rw [e8] at hx
      change _ ∧ _ < _ + 10760 at hx
      rw [c.stk_iff]; omega
  · have h : rs[i]? = some r := h
    have ho := hrs r (List.mem_of_getElem? h)
    refine ⟨ho.map, ho.nw, fun j hj ↦ (ho.mem j hj).elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inr (.inl h))), .inl (List.mem_range'_1.2 ?_)⟩
    have := (List.getElem?_eq_some_iff.1 h).1
    omega

/-- What a walk that writes only the frame has changed. -/
theorem chg {m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} (hwf : (gE m ((frm m0 - 8#64, 10760) :: rs) ro ret).WFRo) {Sx : SState} {m' : MachineData}
    (h : Match (gE m ((frm m0 - 8#64, 10760) :: rs) ro ret) Sx m') {lim : List (Nat × Nat × Nat)} (hl : writesWithin Sx lim = true) (hz : (lim.all fun p ↦ p.1 == 0 && decide (p.2.2 ≤ 10760)) = true) :
    SameOutside m.dmem m'.dmem (Lo S' m0) ∧ Kept m.dmem m'.dmem := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := c.geo
  have e8 : (frm m0 - 8#64).toNat = (frm m0).toNat - 8 := by bv_omega
  refine ⟨(h.sameOutside_within hwf hl).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ ↦ ?_, h.kept_ro hwf⟩
  have := List.all_eq_true.1 hz p hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  rw [this.1] at hb
  cases hb
  unfold Lo
  omega

/-- **From the entry to the call of `__tls_get_addr`.** -/
theorem enter (hp : Placed code k) {ev : BitVec 64} (hdi : reg m0 .rdi = ev) (he : Own R W m0.dmem (ev, 16)) {P : MachineState → Prop}
    (cont : ∀ st1, st1.pc = Kraken.label! "__tls_get_addr@PLT" → Ca S k R W m0 20 st1 → Ran S W m0 bs m0.dmem st1.data.dmem → reg st1.data .rdi = addrOf workerIdTlsIndexLabel →
      reg st1.data .rbx = wordAt m0.dmem ev → reg st1.data .r15 = ev → Eventually (Conf.claim rt (AllocRd S R W m0 bs) (AllocWr S W m0 bs)).tr P st1) :
    Eventually (Conf.claim rt (AllocRd S R W m0 bs) (AllocWr S W m0 bs)).tr P ⟨m0, Host.addrOf (k + 0)⟩ := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := c.geo
  have e8 : (frm m0 - 8#64).toNat = (frm m0).toNat - 8 := by bv_omega
  have e48 : (rspOf m0 - 48#64).toNat = (rspOf m0).toNat - 48 := by bv_omega
  have i0 : ∀ j < 10760, scratchRet m0 S (frm m0 - 8#64 + BitVec.ofNat 64 j) := fun j hj ↦ by
    rw [c.stk_iff, Sym.toNat_add_ofNat _ _ (by omega), e8]; omega
  have i1 := fun j hj ↦ c.push_stk (i := j) hj
  have hem : ∀ j < 16, R (ev + BitVec.ofNat 64 j) ∨ W (ev + BitVec.ofNat 64 j) ∨ HeapGot (ev + BitVec.ofNat 64 j) := he.mem
  have ap : Apart (frm m0 - 8#64) 10760 (rspOf m0 - 48#64) 56 := .inl (by rw [e8, e48]; omega)
  have a0 : Apart (frm m0 - 8#64) 10760 ev 16 := FoldGroup.apart_of_outside (by decide) (by decide) (by rw [e8]; omega) fun j hj hx ↦ c.off _ (hem j hj) (by
    rw [e8] at hx; rw [c.stk_iff]; omega)
  have a1 : Apart (rspOf m0 - 48#64) 56 ev 16 := FoldGroup.apart_of_outside (by decide) (by decide) (by rw [e48]; omega) fun j hj hx ↦ c.off _ (hem j hj) (by
    rw [e48] at hx; rw [c.stk_iff]; omega)
  let rs : List (BitVec 64 × Nat) := [(frm m0 - 8#64, 10760), (rspOf m0 - 48#64, 56), (ev, 16)]
  have hr : ∀ i r, rs[i]? = some r → RgOk S R W m0 bs m0.dmem rs [2] i r := fun i r h ↦ by
    rcases i with _ | _ | _ | i <;> cases h
    · refine ⟨fun j hj ↦ c.stk0 (i0 j hj), by show _ + 10760 ≤ _; rw [e8]; omega, fun j hj ↦ .inr (.inr (.inl (i0 j hj))), .inr ⟨fun j hj ↦ .inr (.inl (i0 j hj)), fun i' r' hne h' ↦ ?_⟩⟩
      rcases i' with _ | _ | _ | i' <;> cases h'
      · exact absurd rfl hne
      · exact ap
      · exact a0
    · refine ⟨fun j hj ↦ c.stk0 (i1 j hj), by show _ + 56 ≤ _; rw [e48]; omega, fun j hj ↦ .inr (.inr (.inl (i1 j hj))), .inr ⟨fun j hj ↦ .inr (.inl (i1 j hj)), fun i' r' hne h' ↦ ?_⟩⟩
      rcases i' with _ | _ | _ | i' <;> cases h'
      · exact ap.symm
      · exact absurd rfl hne
      · exact a1
    · exact ⟨he.map, he.nw, fun j hj ↦ (he.mem j hj).elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inr (.inl h))), .inl (by decide)⟩
  have ef : ∀ x : BitVec 64, x - 4064#64 - 4096#64 - 2592#64 = x - 10752#64 := fun x ↦ by bv_omega
  have f1 : fr1.eval (gE m0 rs [2] (Host.addrOf (k + 20)).toBitVec) = ((rspOf m0 - 48#64) &&& BitVec.ofNat 64 18446744073709551584) - 4064#64 := by
    simp only [fr1, Sym.eval, BinOp.apply, low_W64, ext_W64, show (gE m0 rs [2] (Host.addrOf (k + 20)).toBitVec).base 1 = rspOf m0 - 48#64 from rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have f2 : fr2.eval (gE m0 rs [2] (Host.addrOf (k + 20)).toBitVec) = ((rspOf m0 - 48#64) &&& BitVec.ofNat 64 18446744073709551584) - 4064#64 - 4096#64 := by
    rw [← f1]; simp only [fr2, Sym.eval, BinOp.apply, low_W64, ext_W64]
  have f3 : fr3.eval (gE m0 rs [2] (Host.addrOf (k + 20)).toBitVec) = frm m0 := by
    unfold frm; rw [← ef, ← f2]; simp only [fr3, Sym.eval, BinOp.apply, low_W64, ext_W64]
  have f4 : fr4.eval (gE m0 rs [2] (Host.addrOf (k + 20)).toBitVec) = frm m0 - 8#64 := by
    rw [← f3]; simp only [fr4, Sym.eval, BinOp.apply, low_W64, ext_W64]
  have hm : Match (gE m0 rs [2] (Host.addrOf (k + 20)).toBitVec) enS m0 := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial ⟨?_, ?_, ?_, ?_, trivial⟩
    · show rspOf m0 = rspOf m0 - 48#64 + 48#64
      rw [BitVec.sub_add_cancel]
    · exact hdi.trans (BitVec.add_zero _).symm
    · refine f1.trans ?_
      show _ = frm m0 - 8#64 + 6696#64
      unfold frm
      bv_omega
    · refine f2.trans ?_
      show _ = frm m0 - 8#64 + 2600#64
      unfold frm
      bv_omega
    · refine f3.trans ?_
      show _ = frm m0 - 8#64 + 8#64
      rw [BitVec.sub_add_cancel]
    · exact f4.trans (BitVec.add_zero _).symm
  refine Cl.run (rt := rt) hp (st := ⟨m0, Host.addrOf (k + 0)⟩) hr uEn rfl hm (fun lf hlf ↦ ?_) fun hwf lf hlf st1 h1 _ h3 h4 ↦ ?_
  · obtain rfl := List.mem_singleton.1 hlf
    rfl
  obtain rfl := List.mem_singleton.1 hlf
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := en_regs
  have hs : SameOutside m0.dmem st1.data.dmem fun q ↦ (frm m0).toNat - 8 ≤ q.toNat ∧ q.toNat < (frm m0).toNat + 10752 ∨ (rspOf m0).toNat - 48 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat :=
    (h1.sameOutside_within hwf r8).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> cases hb
      · left; dsimp only at h1 h2; rw [e8] at h1 h2; omega
      · right; dsimp only at h1 h2; rw [e48] at h1 h2; omega
  have hk : Kept m0.dmem st1.data.dmem := h1.kept_ro hwf
  refine cont st1 h3.1 ⟨h3.2, (h1.regs _ _ r1).trans f4, h4.trans c.rule.df, ?_, h1.regs _ _ r5, h1.regs _ _ r6, ⟨fun q hq ↦ hk q (c.stk0 hq), fun q hq ↦ hs q fun hx ↦ c.off q hq (by rw [c.stk_iff]; omega),
    fun p hp ↦ ?_, fun i hi ↦ hs _ fun hx ↦ ?_⟩⟩ ⟨hs.mono fun q hx ↦ .inr (.inl (by rw [c.stk_iff]; omega)), hk⟩ (h1.regs _ _ r4) ?_ ((h1.regs _ _ r7).trans (BitVec.add_zero _))
  · refine (h1.regs _ _ r2).trans ?_
    show rspOf m0 - 48#64 + 40#64 = _
    bv_omega
  · exact LibcWitness.wordAt_of_write h1 (r := 1) (o := p.1) (n := 8) rfl (by revert p; decide) (v := .reg p.2) (r9 p hp) (Nat.mod_eq_of_lt (reg m0 p.2).isLt)
  · beta_reduce at hx
    rw [Sym.toNat_add_ofNat _ _ (by omega)] at hx
    omega
  · refine (h1.regs _ _ r3).trans ((gE_ld (r := 2) (a := ev) (n := 16) rfl).trans ?_)
    rw [BitVec.add_zero]

/-- **A call's stack.** -/
theorem heapCall {i : Nat} {st : MachineState} (h : Ca S k R W m0 i st) : HeapCall rt S S' m0 st := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := c.geo
  have e8 : (rspOf st.data).toNat = (frm m0).toNat - 8 := by rw [h.rsp]; bv_omega
  have sub : ∀ q, scratchRet st.data S' q → scratchRet m0 S q := fun q hq ↦ by
    rw [KeccakGkr.scratchRet_iff (by omega) (by omega)] at hq
    rw [c.stk_iff]; omega
  exact ⟨c.budget, ⟨by omega, by omega, fun j hj ↦ h.pm.stk _ (sub _ (inRange_ofNat hj (by omega)))⟩, sub, .of (by omega) h.df⟩

/-- **After a call**: the claim's bytes off the callees' stack are as they were. -/
theorem back {i : Nat} {st st' : MachineState} (h : Ca S k R W m0 i st) (hc : CallBack S S' R W m0 bs (fun _ ↦ False) st st') :
    Bd S k R W m0 i st' ∧ (∀ q, AllocRd S R W m0 bs q → (q.toNat < (frm m0).toNat - 8 - S' ∨ (frm m0).toNat - 8 ≤ q.toNat) → st'.data.dmem.get? q = st.data.dmem.get? q) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := c.geo
  have e8 : (rspOf st.data).toNat = (frm m0).toNat - 8 := by rw [h.rsp]; bv_omega
  have hsame : ∀ q, AllocRd S R W m0 bs q → (q.toNat < (frm m0).toNat - 8 - S' ∨ (frm m0).toNat - 8 ≤ q.toNat) → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ho ↦
    hc.mem q hq (fun hs ↦ by rw [KeccakGkr.scratch_iff (by omega)] at hs; omega) id
  have e48 : (rspOf m0 - 48#64).toNat = (rspOf m0).toNat - 48 := by bv_omega
  have hi : ∀ i < 56, st'.data.dmem.get? (rspOf m0 - 48#64 + BitVec.ofNat 64 i) = st.data.dmem.get? (rspOf m0 - 48#64 + BitVec.ofNat 64 i) := fun i hi ↦
    hsame _ (.inr (.inr (.inl (c.push_stk hi)))) (.inr (by rw [Sym.toNat_add_ofNat _ _ (by omega), e48]; omega))
  refine ⟨⟨hc.pc.trans h.ret, ?_, hc.df, (hc.regs _ rfl).trans h.rbp, (hc.regs _ rfl).trans h.r12, (hc.regs _ rfl).trans h.r14,
    ⟨fun q hq ↦ hc.mapped q (.inr (.inr (.inl hq))) (h.pm.stk q hq), fun q hq ↦ (hsame q ?_ ?_).trans (h.pm.fix q hq), fun p hp ↦ (h.pm.top p hp).of_agree fun i hi' ↦ ?_, fun i hi' ↦ ?_⟩⟩, hsame⟩
  · rw [hc.rsp, h.rsp, BitVec.sub_add_cancel]
  · exact hq.elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inr (.inl h)))
  · have := c.off q hq
    rw [c.stk_iff] at this
    omega
  · have : p.1 ≤ 40 := by revert p; decide
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hi _ (by omega)
  · have := hi (48 + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
    exact this.trans (h.pm.ret i hi')

end Cl

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
