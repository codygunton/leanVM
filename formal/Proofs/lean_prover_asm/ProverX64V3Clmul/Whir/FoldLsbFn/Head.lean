module

public import ProverX64V3Clmul.Whir.FoldLsbFn.Walks
public import ProverX64V3Clmul.Whir.FnDisp.Heap
public import ProverX64V3Clmul.Whir.FnDisp.Entry
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Eval
public import ProverX64V3Clmul.Whir.Slots.Vals
import all ProverX64V3Clmul.Whir.FoldLsbFn.Walks
import ProverAsm.Heavy
import all ProverX64V3Clmul.Whir.FoldLsbFn.Walks

/-!
# `fold_lsb`: from its entry to its tasks (x86-64)

`head`: the buffer allocated, or a stop at the refused `malloc`; the job's environment written, `IN_TASK` set. The run is then before the pool's dispatch (`c59`), with two threads or more, or before
the call of the job's trampoline (`c173`).
-/

namespace ProverX64V3Clmul.Whir.FoldLsbFn

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.Statement (tableRegions vtableRegions dispatchVtables tlsIndexRegions)
open ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.KeccakGkr.RowsSums (nv_lit nv_add nv_mul nv_shr nv_lt nv_eq)

set_option Elab.async false

@[expose] public section

/-- `IN_TASK` of the calling thread. -/
def itA [Kraken.Labels] (sc : Scratches) : BitVec 64 := sc.tbs 0 + addrOf inTaskDtpoffLabel

/-- The call, as the walk with a heap takes it. -/
def fx [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sc : Scratches) (m : MachineData) : Fx where
  rt := rt
  σ0 := σ
  m0 := m
  S := S
  F := F
  Rd q := InRange (addrOf topologyLabel) 20 q ∨ InRange (gotAddr "malloc") 8 q ∨ InRange (addrOf inTaskTlsIndexLabel) 16 q
  Wr := InRange (itA sc) 1

/-- The call, as the kit of dispatching functions takes it. -/
def fn [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (xs : List E) (m : MachineData) : FnDisp.Fn :=
  ⟨rt, S, σ, T, pool, wp, cell, sc, m, rw xs sc m, ro⟩

/-- The addresses of the regions. -/
structure Gs [Kraken.Labels] (sc : Scratches) (g : Nat → BitVec 64) : Prop where
  topo : g 18 = addrOf topologyLabel
  got : g 19 = gotAddr "malloc"
  it : g 20 = itA sc

/-- The result's buffer, for `h` elements. -/
def BufAt (new : List (BitVec 64 × Nat)) (p : BitVec 64) (h : Nat) : Prop :=
  p ≠ 0 ∧ p.toNat % 8 = 0 ∧ if h = 0 then new = [] else new = [(p, 24 * h)]

/-- `malloc`'s return, for `n` inputs. -/
def P19 [Host] (sc : Scratches) (n : Nat) (new : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (_ : MachineData) : Prop :=
  Gs sc g ∧ g 23 = BitVec.ofNat 64 (n / 2) ∧ 0 < n / 2 ∧ Got [] new (g 21) (24 * (n / 2))

def P25 [Kraken.Labels] (sc : Scratches) (n : Nat) (new : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (_ : MachineData) : Prop :=
  Gs sc g ∧ g 23 = BitVec.ofNat 64 (n / 2) ∧ BufAt new (g 24) (n / 2)

def P42 [Kraken.Labels] (sc : Scratches) (n : Nat) (new : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P25 sc n new g d ∧ g 25 = sc.tbs 0

/-- The number of the job's tasks. -/
def tasksOf (n : Nat) : Nat := (n / 2 + 2047) / 2048

def PT [Kraken.Labels] (sc : Scratches) (n : Nat) (Q : Prop) (new : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P25 sc n new g d ∧ g 26 = itA sc ∧ g 27 = BitVec.ofNat 64 (tasksOf n) ∧ Q

def half : Sym := .bin .shr .W64 (.var 3) (.lit 1)
def bytes : Sym := .bin .add .W64 (.bin .mul .W64 half (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 half (.lit 8)) (.lit 2))
def cntS : Sym := .bin .shr .W64 (.bin .add .W64 (.var 23) (.lit 2047)) (.lit 11)

/-- The ghosts of the edges. -/
def s25 : List (Nat × Sym) := [(23, half), (24, .lit 8)]
def s19 : List (Nat × Sym) := [(23, half), (22, bytes)]
def s25' : List (Nat × Sym) := [(24, .var 21)]
def sT : List (Nat × Sym) := [(26, itS), (27, cntS)]
def limT : List (Nat × Nat × Nat) := [(3, 0, 1)]

end

theorem k0_25 : edgeC F s25 c0 c25 w0.S0 = true := by decide +kernel
theorem k0_19 : callC F s19 [(.rax, 21)] c0 c19 w0.S1 [] [] = true := by decide +kernel
theorem k0_r : w0.S1.reg .rsp = some (.ptr 0 0) ∧ w0.S1.reg .rdi = some bytes := by decide +kernel
theorem k19_25 : edgeC F s25' c19 c25 w19.S1 = true := by decide +kernel
theorem k19_r : w19.S0.reg .rdi = some (.lit 8) ∧ c19.regs.lookup .rsp = some (.ptr 0 8) ∧ c19.regs.lookup .rax = some (.var 21) := by decide +kernel
theorem k25_42 : callC F [] [(.rax, 25)] c25 c42 w25.S0 [] [] = true := by decide +kernel
theorem k25_r : w25.S0.reg .rsp = some (.ptr 0 0) ∧ w25.S0.reg .rdi = some (.label inTaskTlsIndexLabel) := by decide +kernel
theorem k42_a : edgeC F sT c42 c173 w42.S0 limT = true := by decide +kernel
theorem k42_b : edgeC F sT c42 c173 w42.S1 limT = true := by decide +kernel
theorem k42_c : edgeC F sT c42 c59 w42.S1 limT = true := by decide +kernel

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {xs : List E} {r : E} {m : MachineData}

theorem ro_mem : (addrOf inTaskTlsIndexLabel, 16) ∈ ro := by simp [ro, tlsIndexRegions]
theorem it_mem : (itA sc, 1) ∈ rw xs sc m := by simp [rw, itA]

/-- **The entry, as the kit takes it.** -/
theorem fnOk (h : FoldLsbPre rt S σ T pool wp cell sc xs r m) : (fn rt S σ T pool wp cell sc xs m).Ok :=
  ⟨h.rt, h.rule, h.ready, h.apart, h.scratches, h.shared, h.stack, h.panic.1.1⟩

theorem fxOk (h : FoldLsbPre rt S σ T pool wp cell sc xs r m) (hS : F ≤ S) : Ok (fx rt S σ sc m) := by
  have hc := fnOk h
  have nil : ∀ {q}, ¬ InRegions [] q := fun ⟨_, h, _⟩ ↦ (nomatch h)
  have base : ∀ {q}, ¬ σ.own q → (m.dmem.get? q).isSome → ¬ HeapBase σ m [] q := fun h1 h2 h ↦ h.elim h1 fun h ↦ h.elim (not_none_of_some h2) nil
  have hit : ∀ {q}, InRange (itA sc) 1 q → ¬ scratchRet m S q ∧ ¬ σ.own q ∧ GotApart q 1 ∧ (m.dmem.get? q).isSome := fun hq ↦ by
    obtain ⟨h1, h2, h3, -⟩ := hc.reg (List.mem_append_left _ it_mem) hq
    obtain ⟨i, hi, rfl⟩ := FnDisp.off_of_inRange hq
    exact ⟨h1, h2, h3, h.inTask.1 i hi⟩
  have got1 : ∀ {q}, GotApart q 1 → ∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i := fun hq l hl i hi e ↦ hq l hl i hi (by rw [← e]; exact inRange_self (by decide))
  refine ⟨h.rt.1, hS, h.rule.1, by show 192 % 16 = 0; decide, fun q hq ↦ ?_, fun q hq ↦ (hit hq).1, fun q hq ↦ ?_⟩
  · rcases hq with hq | hq
    · obtain ⟨i, hi, e⟩ := FnDisp.off_of_inRange hq
      exact ⟨base (h.rt.2.2.2.1 q hq) (by rw [e]; exact h.rt.1.2.2 i hi), fun l hl i hi e ↦ h.rt.2.2.2.2.2 l hl i hi (e ▸ hq)⟩
    · obtain ⟨-, h2, h3, h4⟩ := hit hq
      exact ⟨base h2 h4, got1 h3⟩
  · have key : ¬ scratchRet m S q ∧ ¬ σ.own q ∧ (m.dmem.get? q).isSome ∧ ¬ InRange (itA sc) 1 q := by
      rcases hq with hq | hq | hq
      · obtain ⟨h1, h2, -, -, h5, h6⟩ := hc.used (q := q) (.inl (.inr (.inl hq)))
        exact ⟨h1, h2, h6, fun hx ↦ h5 ⟨_, List.mem_append_left _ it_mem, hx⟩⟩
      · obtain ⟨i, hi, rfl⟩ := FnDisp.off_of_inRange hq
        have hl : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
        obtain ⟨h1, -, h3⟩ := h.rt.2.2.2.2.1.1 _ hl
        exact ⟨h.rt.2.2.2.2.2 _ hl i hi, h3 i hi, h1.1 i hi, fun hx ↦ got1 (hit hx).2.2.1 _ hl i hi rfl⟩
      · obtain ⟨h1, h2, -⟩ := hc.reg (List.mem_append_right _ ro_mem) hq
        obtain ⟨i, hi, rfl⟩ := FnDisp.off_of_inRange hq
        exact ⟨h1, h2, h.index.1 i hi, fun hx ↦ hc.rw_ro it_mem ro_mem hx hq⟩
    exact ⟨base key.2.1 key.2.2.1, fun hs ↦ hs.elim key.1 key.2.2.2⟩

/-- **The regions of each cut** before the tasks. -/
theorem regsB (h : FoldLsbPre rt S σ T pool wp cell sc xs r m) (hS : F ≤ S) {L : Lay} (hF : L.F = F) (hr : L.ro = ro0) (ha : L.al = []) {B : Cut2} (hs : Shape L [] [] [(20, 1)] B)
    {new : List (BitVec 64 × Nat)} {d : MachineData} (hp : Hp (fx rt S σ sc m) new d) {g : Nat → BitVec 64} (hg : Gs sc g) : Regs (fx rt S σ sc m) B new g := by
  have hc := fnOk h
  refine hs.regs hF (by rw [ha]; exact fun _ h ↦ (nomatch h)) (fxOk h hS) hp (fun p hp' ↦ ?_) (fun _ h ↦ (nomatch h)) (fun p hp' ↦ ?_) (List.pairwise_singleton ..) fun _ _ _ h ↦ (nomatch h)
  · rw [hr] at hp'
    have hp' : p ∈ [(18, 20), (19, 8)] := hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · simp only [hg.topo]
      exact ⟨h.shared.2.1, by decide, fun i hi ↦ .inl (inRange_lt hi)⟩
    · simp only [hg.got]
      exact ⟨(h.rt.2.2.2.2.1.1 "malloc" (by simp [runtimeSyms])).2.1, by decide, fun i hi ↦ .inr (.inl (inRange_lt hi))⟩
  · rw [List.mem_singleton.1 hp']
    simp only [hg.it]
    exact .inl ⟨(hc.apart.entry (List.mem_append_left _ it_mem)).1.1, by decide, fun i hi ↦ inRange_lt hi⟩

omit [Host] in
theorem shL0 (i : Nat) (regs words vr al ret) : Shape L0 [] [] [(20, 1)] (L0.cut i [] [] [(20, 1)] regs words vr al ret) := Lay.cut_shape ..
omit [Host] in
theorem shL1 (i : Nat) (regs words vr al ret) : Shape L1 [] [] [(20, 1)] (L1.cut i [] [] [(20, 1)] regs words vr al ret) := Lay.cut_shape ..

theorem len_lt (h : FoldLsbPre rt S σ T pool wp cell sc xs r m) : xs.length < 2 ^ 60 := by
  have := h.x.1
  unfold NoWrap at this
  omega

end

section
variable [Host] {rt : Runtime} {S S0 : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {xs : List E} {r : E} {m : MachineData} {k : Nat}
  {g : Nat → BitVec 64} {st : MachineState} {new : List (BitVec 64 × Nat)}

/-- The ghosts at the entry. -/
private def g0 (sc : Scratches) (m : MachineData) (j : Nat) : BitVec 64 :=
  if j = 18 then addrOf topologyLabel else if j = 19 then gotAddr "malloc" else if j = 20 then itA sc else fixedG m F j

theorem topo_word (h : FoldLsbPre rt S σ T pool wp cell sc xs r m) : WordAt m.dmem (addrOf topologyLabel + 16#64) 4 0 := by
  obtain ⟨_, _, -, -, h3, -⟩ := h.ready.1.1
  exact h3

/-- **The entry.** -/
theorem atEntry (h : FoldLsbPre rt S σ T pool wp cell sc xs r m) (hS : F ≤ S) : ∃ g, HAt (fx rt S σ sc m) k c0 [] (fun g _ ↦ Gs sc g) g ⟨m, Host.addrOf k⟩ := by
  have hx := fxOk h hS
  have hg : Gs sc (g0 sc m) := ⟨rfl, rfl, rfl⟩
  have lo : ∀ j < 18, g0 sc m j = fixedG m F j := fun j hj ↦ by
    unfold g0; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hf : Fixed m F (g0 sc m) := ⟨fun r ↦ (lo _ (by cases r <;> decide)).trans (fixedG_reg _ _ r), (lo 16 (by decide)).trans rfl, by
    rw [lo 17 (by decide)]; exact BitVec.sub_add_cancel _ _⟩
  have hp : Hp (fx rt S σ sc m) [] m := Hp.start (x := fx rt S σ sc m) ⟨h.rt.2.1, h.rt.2.2.1, h.rt.2.2.2.2.1⟩ (fun _ h ↦ (nomatch h)) h.rule.2
  have hR := regsB (B := c0) h hS rfl rfl rfl (shL0 0 _ _ [] [] 19) hp hg
  refine ⟨g0 sc m, HAt.start hx hf hp hR rfl rfl (fun p hp' ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp' ↦ ?_) (fun _ h ↦ (nomatch h)) (fun _ _ ↦ rfl) hg⟩
  · have hp' : p ∈ ([(.rsp, .ptr 0 192), (.rbx, .var 1), (.rcx, .var 2), (.rdx, .var 3), (.rsi, .var 4), (.rdi, .var 5), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13), (.r14, .var 14),
      (.r15, .var 15)] : List (Reg64 × Sym)) := hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf.base.symm
    · exact (hf.regs .rbx).symm
    · exact (hf.regs .rcx).symm
    · exact (hf.regs .rdx).symm
    · exact (hf.regs .rsi).symm
    · exact (hf.regs .rdi).symm
    · exact (hf.regs .rbp).symm
    · exact (hf.regs .r12).symm
    · exact (hf.regs .r13).symm
    · exact (hf.regs .r14).symm
    · exact (hf.regs .r15).symm
  · have word0 : ∀ {a v : BitVec 64} {n i : Nat}, WordAt m.dmem a n v.toNat → i < n → n ≤ 8 → m.dmem.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf v i) := fun hv hi _ ↦ (hv.byte hi).trans (congrArg some (LibcWitness.byteOf_eq _ _).symm)
    have hw : w ∈ ([⟨3, 0, 1, .lit 0⟩, ⟨0, 192, 8, .var 16⟩, ⟨1, 16, 4, .lit 0⟩, ⟨2, 0, 8, .label "malloc"⟩] : List Write) := hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · show m.dmem.get? (itA sc + BitVec.ofNat 64 (0 + i)) = some (Sym.byteOf 0#64 i)
      rw [Nat.zero_add]
      exact word0 (v := 0#64) h.inTask hi (by decide)
    · show m.dmem.get? (g0 sc m 17 + BitVec.ofNat 64 (192 + i)) = some (Sym.byteOf (g0 sc m 16) i)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, show g0 sc m 17 + BitVec.ofNat 64 192 = rspOf m from hf.base, hf.ret]
      refine get?_of_word (fun j hj ↦ ?_) hi
      have := h.rt.1.2.2 (S + j) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
    · show m.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 (16 + i)) = some (Sym.byteOf 0#64 i)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact word0 (v := 0#64) (topo_word h) hi (by decide)
    · show m.dmem.get? (gotAddr "malloc" + BitVec.ofNat 64 (0 + i)) = some (Sym.byteOf (Kraken.Labels.label! "malloc").toBitVec i)
      rw [Nat.zero_add]
      exact word0 (h.rt.2.2.2.2.1.1 "malloc" (by simp [runtimeSyms])).1 hi (by decide)
  · have hp' : p ∈ labs0 := hp'
    simp only [labs0, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl <;> rfl

/-! ## The values -/

theorem v3 (h : FoldLsbPre rt S σ T pool wp cell sc xs r m) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} (hA : HAt (fx rt S σ sc m) k A new P g st) :
    (Sym.var 3).eval (A.envAt k g st.data) = BitVec.ofNat 64 xs.length := by
  have h1 : g 3 = reg m .rdx := hA.at2.fixed.regs .rdx
  show g 3 = _
  rw [h1, ← h.len, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem halfV (h : FoldLsbPre rt S σ T pool wp cell sc xs r m) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} (hA : HAt (fx rt S σ sc m) k A new P g st) :
    half.eval (A.envAt k g st.data) = BitVec.ofNat 64 (xs.length / 2) := nv_shr (v3 h hA) (by have := len_lt h; omega) (n := 1) (by decide)

/-- **From the entry to the buffer**, or to the refused `malloc`. -/
theorem toBuffer (hp : Placed Whir.WhirFoldLsb.code k) (h : FoldLsbPre rt S σ T pool wp cell sc xs r m) (hS : S0 + F ≤ S) (hlib : MallocSpec rt S0) :
    Eventually (step1 Host.exe) (fun st ↦ (∃ new g, HAt (fx rt S σ sc m) k c25 new (P25 sc xs.length new) g st) ∨ StageStop (foldLsbStage k) ⟨m, Host.addrOf k⟩ st) ⟨m, Host.addrOf k⟩ := by
  have hS' : F ≤ S := by omega
  have hx := fxOk h hS'
  have hn := len_lt h
  obtain ⟨g, hA⟩ := atEntry (k := k) h hS'
  have hh := halfV h hA
  have hz := nv_eq hh (nv_lit (E := c0.envAt k g m) 0) (by omega) (by decide)
  refine (eventually_reaches (Q := fun st1 ↦ (∃ new g, HAt (fx rt S σ sc m) k c25 new (P25 sc xs.length new) g st1) ∨
      ¬ xs.length / 2 = 0 ∧ Match (c0.envAt k g m) w0.S1 st1.data ∧ Stop.Ok (c0.envAt k g m) k st1 (.call "malloc" 19)) ?_).bind fun st1 ⟨h1, r1⟩ ↦ ?_
  · refine hA.at2.walk hp w0 ⟨trivial, rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ .done _ (.inl ⟨[], _, hA.edge (B := c25) (σ := s25) (P' := P25 sc xs.length []) hx hm hpc k0_25 (fun hp' ↦ ?_) (fun _ h ↦ (nomatch h)) fun _ _ ↦ ?_⟩),
      fun st1 ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ⟨of_decide_eq_false (hz.symm.trans hc.1), hm, hpc⟩), trivial⟩
    · exact regsB h hS' rfl rfl rfl (shL1 25 _ _ [] [] 42) hp' ⟨hA.p.topo, hA.p.got, hA.p.it⟩
    · have h0 : xs.length / 2 = 0 := of_decide_eq_true (hz.symm.trans hc.1)
      exact ⟨⟨hA.p.topo, hA.p.got, hA.p.it⟩, hh, show BitVec.ofNat 64 8 ≠ 0 by decide, show (BitVec.ofNat 64 8).toNat % 8 = 0 by decide, by rw [h0]; rfl⟩
  · rcases h1 with h1 | ⟨h0, hm, hpc⟩
    · exact .done _ (.inl h1)
    have hrdi : (reg st1.data .rdi).toNat = 24 * (xs.length / 2) := by
      have e := hm.regs .rdi _ k0_r.2
      have v := nv_add (nv_mul hh 8) (nv_mul (nv_mul hh 8) 2)
      rw [show reg st1.data .rdi = _ from e, show bytes.eval (c0.envAt k g m) = _ from v, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have hsp1 := hA.rsp hm k0_r.1
    refine (eventually_reaches (hA.malloc hx hm hpc (Stp := fun _ ↦ False) hlib hS k0_r.1 hrdi (by omega) (B := c19) rfl k0_19 (P' := fun new ↦ P19 sc xs.length new) fun d2 new' hgot hp2 _ ↦
      ⟨regsB h hS' rfl rfl rfl (shL1 19 _ _ [] [] 327) hp2 ⟨hA.p.topo, hA.p.got, hA.p.it⟩, fun _ h ↦ (nomatch h), ⟨hA.p.topo, hA.p.got, hA.p.it⟩, hh, by omega, hgot⟩)).bind fun st2 ⟨h2, r2⟩ ↦ ?_
    obtain ⟨new', hB⟩ := h2.resolve_right id
    obtain ⟨hg, h23, hpos, hgot⟩ := hB.p
    generalize gC s19 [(.rax, 21)] [] (c0.envAt k g m) st2.data = g2 at hB hg h23 hgot
    have hax : reg st2.data .rax = g2 21 := hB.at2.m.regs .rax _ k19_r.2.2
    refine (eventually_reaches (Q := fun st3 ↦ (∃ new g, HAt (fx rt S σ sc m) k c25 new (P25 sc xs.length new) g st3) ∨ g2 21 = 0 ∧ st3.pc = Kraken.Labels.label! rawVecHandleErrorLabel ∧
      reg st3.data .rdi ≠ 0) ?_).mono fun st3 ⟨h3, r3⟩ ↦ h3.imp_right fun ⟨e0, hpc3, hdi⟩ ↦ ?_
    · have hz2 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 21) (.var 21)) (.lit 0)).eval (c19.envAt k g2 st2.data) = decide ((g2 21).toNat = 0) :=
        Slots.isZero_ev (a := .var 21) (by show g2 21 = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) (g2 21).isLt
      refine hB.at2.walk hp w19 ⟨rfl, trivial, trivial⟩ ⟨fun st3 ⟨hm3, hc, hpc3⟩ ↦ .done _ (.inr ⟨?_, hpc3.1, ?_⟩), fun st3 ⟨hm3, hc, hpc3⟩ ↦ .done _ (.inl ⟨new', _,
        hB.edge (B := c25) (σ := s25') (P' := P25 sc xs.length new') hx hm3 hpc3 k19_25 (fun hp' ↦ ?_) (fun _ h ↦ (nomatch h)) fun _ _ ↦ ?_⟩), trivial⟩
      · exact BitVec.eq_of_toNat_eq (of_decide_eq_true (hz2.symm.trans hc.1))
      · rw [show reg st3.data .rdi = _ from hm3.regs .rdi _ k19_r.1]; exact show BitVec.ofNat 64 8 ≠ 0 by decide
      · exact regsB h hS' rfl rfl rfl (shL1 25 _ _ [] [] 42) hp' ⟨hg.topo, hg.got, hg.it⟩
      · have hne := of_decide_eq_false (hz2.symm.trans hc.1)
        obtain ⟨e, -⟩ | ⟨e1, e2, e3⟩ := hgot.cases
        · rw [e] at hne; exact absurd rfl hne
        · refine ⟨⟨hg.topo, hg.got, hg.it⟩, h23, e1, e2 3 (by decide) (by omega), ?_⟩
          rw [ite_eq_right (by omega)]; exact e3
    · refine (nullFrom_malloc (s0 := ⟨m, Host.addrOf k⟩) r1 hpc.1 (hpc.2.trans hB.at2.pc.symm) r2 ?_ (hax.trans e0)).stop (exit := ProverAsm.Contract.Prove.Cut.RefusedExit) ?_ r3 (.inl ⟨hpc3, hdi, (hgot.cases.resolve_right fun h ↦ h.1 e0).2.2⟩)
      · rw [hsp1, show rspOf st2.data = _ from hB.at2.m.regs .rsp _ k19_r.2.1]
        show (c19.envAt k g2 st2.data).base 0 + BitVec.ofInt 64 8 = _
        rw [← base_eq hB.at2.fixed]; rfl
      · rw [hB.at2.pc]
        exact malloc_mem (F := Whir.WhirFoldLsb.code) (k := k) (i := 18) (by decide +kernel)

/-- **From the buffer to the tasks.** -/
theorem toTasks (hp : Placed Whir.WhirFoldLsb.code k) (h : FoldLsbPre rt S σ T pool wp cell sc xs r m) (hS : S0 + F ≤ S) (htls : TlsGetAddrSpec rt S0 (sc.tbs 0)) (hplt : PltJmp "__tls_get_addr")
    (hA : HAt (fx rt S σ sc m) k c25 new (P25 sc xs.length new) g st) :
    Eventually (step1 Host.exe) (fun st ↦ (∃ g, HAt (fx rt S σ sc m) k c173 new (PT sc xs.length True new) g st) ∨
      ∃ g, HAt (fx rt S σ sc m) k c59 new (PT sc xs.length (2 ≤ T ∧ 2 ≤ xs.length / 2) new) g st) st := by
  have hS' : F ≤ S := by omega
  have hx := fxOk h hS'
  have hn := len_lt h
  obtain ⟨hg, h23, hbuf⟩ := hA.p
  refine hA.at2.walk hp w25 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine (hA.tls hx hm hpc (Stp := fun _ ↦ False) htls hplt hS k25_r.1 (t := addrOf inTaskTlsIndexLabel) (hm.regs .rdi _ k25_r.2) (fun q hq ↦ .inr (.inr hq)) h.index.2.1 h.index.2.2
    (B := c42) rfl k25_42 (P' := P42 sc xs.length new) fun d2 hax hp2 _ ↦ ?_).bind fun st2 h2 ↦ ?_
  · have hg' : Gs sc (gC [] [(.rax, 25)] [] (c25.envAt k g st.data) d2) := ⟨hg.topo, hg.got, hg.it⟩
    refine ⟨regsB h hS' rfl rfl rfl (shL1 42 _ _ [] [(itS, 3, 0)] 0) hp2 hg', fun q hq ↦ ?_, ⟨hg', h23, hbuf⟩, hax⟩
    rw [List.mem_singleton.1 (show q ∈ [(itS, 3, (0 : Int))] from hq)]
    show BinOp.apply .add .W64 (reg d2 .rax) (Kraken.Labels.label! inTaskDtpoffLabel).toBitVec = g 20 + BitVec.ofInt 64 0
    rw [hax, hg.it, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  · have hB := h2.resolve_right id
    obtain ⟨⟨hg2, h23', hbuf'⟩, h25⟩ := hB.p
    generalize gC [] [(.rax, 25)] [] (c25.envAt k g st.data) st2.data = g2 at hB hg2 h23' hbuf' h25
    have hx3 := v3 h hB
    -- the facts at both ends
    have fin : ∀ {Q : Prop} {d}, Q → PT sc xs.length Q new (gOf sT (c42.envAt k g2 st2.data)) d := fun hQ ↦ by
      refine ⟨⟨⟨hg2.topo, hg2.got, hg2.it⟩, h23', hbuf'⟩, ?_, ?_, hQ⟩
      · show BinOp.apply .add .W64 (g2 25) (Kraken.Labels.label! inTaskDtpoffLabel).toBitVec = _
        rw [h25]; simp only [BinOp.apply, low_W64, ext_W64]; rfl
      · exact nv_shr (E := c42.envAt k g2 st2.data) (nv_add (a := .var 23) (x := xs.length / 2) h23' (nv_lit 2047)) (by omega) (n := 11) (by decide)
    obtain ⟨perf, eff, hperf, heff, -, hsum, hT1⟩ := h.ready.1.1
    have hTlt : T < 2 ^ 64 := by
      by_cases hT : 2 ≤ T
      · have hw := ((h.ready.1.2.1 hT).words).2.2.2.2.1
        exact hw.2 ▸ wordOf_lt_pow _ _ 8
      · omega
    have rd : ∀ {o v : Nat}, o + 8 ≤ 20 → WordAt m.dmem (addrOf topologyLabel + BitVec.ofNat 64 o) 8 v → (Sym.load 1 o 8).eval (c42.envAt k g2 st2.data) = BitVec.ofNat 64 v := fun {o v} ho hv ↦ by
      show (c42.envAt k g2 st2.data).load 1 o 8 = _
      have hb : (c42.envAt k g2 st2.data).base 1 = addrOf topologyLabel := hg2.topo
      refine LibcWitness.load_of_wordAt ?_
      rw [hb]
      refine hv.of_agree fun i hi ↦ hB.hp.read hx (.inl ?_)
      rw [add_ofNat_add]
      exact inRange_lt (by omega)
    have eT := nv_add (rd (o := 8) (by decide) heff) (rd (o := 0) (by decide) (by rw [BitVec.add_zero]; exact hperf))
    have hc1 := nv_lt eT (nv_lit 1) (by omega) (by decide)
    have hc2 := nv_eq eT (nv_lit 1) (by omega) (by decide)
    have hcw := nv_lt hx3 (nv_lit 4098) (by omega) (by decide)
    have hlim : ∀ {d i al ret w}, Hp (fx rt S σ sc m) new d → Regs (fx rt S σ sc m) (L1.cut i [] [] [(20, 1)] (rA ++ [(.rbp, .var 24), (.r15, .var 27)]) w [] al ret) new
        (gOf sT (c42.envAt k g2 st2.data)) := fun hp' ↦ regsB h hS' rfl rfl rfl (shL1 _ _ _ [] _ _) hp' ⟨hg2.topo, hg2.got, hg2.it⟩
    refine hB.at2.walk hp w42 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ .done _ (.inl ⟨_, hB.edge (B := c173) (σ := sT) (P' := PT sc xs.length True new) hx hm3 hpc3 k42_a hlim (fun _ h ↦ (nomatch h)) fun _ _ ↦ fin trivial⟩),
      fun st3 ⟨hm3, _, hpc3⟩ ↦ .done _ (.inl ⟨_, hB.edge (B := c173) (σ := sT) (P' := PT sc xs.length True new) hx hm3 hpc3 k42_b hlim (fun _ h ↦ (nomatch h)) fun _ _ ↦ fin trivial⟩),
      fun st3 ⟨hm3, hc, hpc3⟩ ↦ .done _ (.inr ⟨_, hB.edge (B := c59) (σ := sT) (P' := PT sc xs.length (2 ≤ T ∧ 2 ≤ xs.length / 2) new) hx hm3 hpc3 k42_c hlim (fun _ h ↦ (nomatch h)) fun _ _ ↦ fin ⟨?_, ?_⟩⟩), trivial⟩
    · have hh : ((SBool.cmp .ult .W64 _ (.lit 1)).eval (c42.envAt k g2 st2.data) || (SBool.cmp .eq .W64 _ (.lit 1)).eval (c42.envAt k g2 st2.data)) = false := hc.1
      rw [hc1, hc2, Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not] at hh
      omega
    · have := of_decide_eq_false (hcw.symm.trans hc.2.1)
      omega

#guard_axioms toBuffer
#guard_axioms toTasks

end

end

end ProverX64V3Clmul.Whir.FoldLsbFn
