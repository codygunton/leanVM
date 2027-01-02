module

public import ProverX64V3Clmul.Whir.EqualBlocks.Contract
import ProverX64V3Clmul.Whir.EqualBlocks.Checks
import ProverX64V3Clmul.KeccakGkr.RowsSums.SlotKit
import all ProverX64V3Clmul.Whir.EqualBlocks.Checks
import ProverAsm.Heavy

/-!
# `equal_blocks`' trampoline meets its contract (x86-64)

`entry`; `first` the task `0`, which compares nothing; `call` a later task's call of `bcmp`, `back` its byte; `next` the next task, or the epilogue.
`equalBlocks_run`: **`EqualBlocksRun`**.
-/

namespace ProverX64V3Clmul.Whir.EqualBlocks

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks
open ProverX64V3Clmul.Whir.ChunkWalk (byte_of_word)
open ProverX64V3Clmul.Whir.Slots (Cx Good Obj WObj regsC limC Keep leafX edgeX edgeC_low atCut)
open ProverX64V3Clmul.KeccakGkr.RowsSums (noH edgeC num_eq nv_lit nv_add nv_shl nv_lt nv_eq nv_not pv_add alias_eq)

set_option Elab.async false

section
variable [Kraken.Labels]

/-- The claim as a stretch of code. -/
def cx (A : EqualBlocksAt) (stack : Array K) (c : Claim) (m : MachineData) (S : Nat) : Cx := ⟨m, S, 64, A.Reads stack, A.W stack c⟩

/-- **What a claim finds.** -/
structure Hyp (A : EqualBlocksAt) (stack : Array K) (c : Claim) (m : MachineData) (S B : Nat) : Prop where
  lt : c.start < c.stop
  le : c.stop ≤ blocks stack
  rdi : reg m .rdi = A.data
  rsi : (reg m .rsi).toNat = c.start
  rdx : (reg m .rdx).toNat = c.stop
  stk : StackOk m S
  al : (rspOf m).toNat % 16 = 8
  off : ∀ q, scratchRet m S q → ¬ A.Bytes stack q
  inv : A.Inv stack m.dmem
  df : m.df = false
  room : 64 + B ≤ S

variable {A : EqualBlocksAt} {stack : Array K} {c : Claim} {m : MachineData} {S B : Nat}

theorem Hyp.good (h : Hyp A stack c m S B) : Good (cx A stack c m S) where
  stk := h.stk
  al := h.al
  room := by have := h.room; show 64 ≤ S; omega
  df := h.df
  reads q hq := ⟨inv_mapped h.inv hq, fun hs ↦ h.off q hs (.inl hq), fun ho ↦ h.inv.apart q (EqualBlocksAt.W.out ho) hq⟩
  owns q hq := ⟨by
    have := h.inv.mapped (q - A.out).toNat (EqualBlocksAt.W.out hq)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this, fun hs ↦ h.off q hs (.inr (EqualBlocksAt.W.out hq))⟩

theorem Hyp.nums (h : Hyp A stack c m S B) : c.stop < 2 ^ 64 ∧ A.out.toNat + blocks stack < 2 ^ 64 ∧ A.blk.toNat + 8192 * blocks stack ≤ 2 ^ 64 := by
  have h1 := h.inv.fits
  have h2 : A.blk.toNat + 8 * stack.toList.length ≤ 2 ^ 64 := h.inv.ks.1
  have h3 := h.le
  rw [Array.length_toList] at h2
  unfold blocks at *
  omega

/-- The place of task `t`'s byte. -/
theorem Hyp.at (h : Hyp A stack c m S B) {t : Nat} (ht : t < c.stop) : (A.out + BitVec.ofNat 64 t).toNat = A.out.toNat + t ∧ (A.out + BitVec.ofNat 64 t - A.out).toNat = t := by
  have := h.nums; have := h.le
  have e : (A.out + BitVec.ofNat 64 t).toNat = A.out.toNat + t := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact ⟨e, toNat_add_ofNat_sub _ (by omega)⟩

/-- The ghosts that no edge sets. -/
structure Lo (A : EqualBlocksAt) (stack : Array K) (g : Nat → BitVec 64) : Prop where
  g20 : g 20 = A.e
  g21 : g 21 = A.bp
  g22 : g 22 = A.sl
  g23 : g 23 = gotAddr "bcmp"
  g24 : g 24 = A.out
  g25 : g 25 = A.blk
  g26 : g 26 = BitVec.ofNat 64 (blocks stack)

/-- **At task `t`.** -/
structure P (A : EqualBlocksAt) (stack : Array K) (c : Claim) (m : MachineData) (S t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  lo : Lo A stack g
  st : c.start ≤ t
  lt : t < c.stop
  g30 : g 30 = A.out + BitVec.ofNat 64 t
  g40 : g 40 = BitVec.ofNat 64 t
  g41 : g 41 = BitVec.ofNat 64 (8192 * t)
  keep : Keep (cx A stack c m S) d
  done : ∀ b, c.start ≤ b → b < t → d.dmem.get? (A.out + BitVec.ofNat 64 b) = some (bit stack b)

/-- **Back from `bcmp`**: the result tells the task's byte. -/
def PR (A : EqualBlocksAt) (stack : Array K) (c : Claim) (m : MachineData) (S t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P A stack c m S t g d ∧ bit stack t = if (g 50).setWidth 32 = 0 then 1 else 0

/-- **Past the last task.** -/
def PX (A : EqualBlocksAt) (stack : Array K) (c : Claim) (m : MachineData) (S : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Lo A stack g ∧ Keep (cx A stack c m S) d ∧ ∀ b, c.start ≤ b → b < c.stop → d.dmem.get? (A.out + BitVec.ofNat 64 b) = some (bit stack b)

theorem robj (h : Hyp A stack c m S B) {g : Nat → BitVec 64} (hf : Fixed m 64 g) (hl : Lo A stack g) : ∀ p ∈ ros, Obj (cx A stack c m S) (g p.1) p.2 := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := h.inv.noWrap
  have g5 : g 5 = A.data := (hf.regs .rdi).trans h.rdi
  have mk : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → 0 < n → (∀ q, InRange a n q → A.Reads stack q) → Obj (cx A stack c m S) a n := fun {a n} hw h0 hR ↦
    ⟨hw, h0, fun i hi ↦ hR _ (by unfold NoWrap at hw; rw [InRange, toNat_add_ofNat_sub _ (by omega)]; exact hi)⟩
  intro p hp
  simp only [ros, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · show Obj _ (g 5) 8; rw [g5]; exact mk n1 (by decide) fun _ h ↦ .inl h
  · show Obj _ (g 20) 16; rw [hl.g20]; exact mk n2 (by decide) fun _ h ↦ .inr (.inl h)
  · show Obj _ (g 21) 8; rw [hl.g21]; exact mk n3 (by decide) fun _ h ↦ .inr (.inr (.inl h))
  · show Obj _ (g 22) 16; rw [hl.g22]; exact mk n4 (by decide) fun _ h ↦ .inr (.inr (.inr (.inl h)))
  · show Obj _ (g 23) 8; rw [hl.g23]; exact mk n5 (by decide) fun _ h ↦ .inr (.inr (.inr (.inr (.inr h))))

/-- The regions of a cut without the task's byte. -/
theorem regs0 (h : Hyp A stack c m S B) {g : Nat → BitVec 64} (hf : Fixed m 64 g) (hl : Lo A stack g) {C : Cut2} (hC : regsC 64 C ros [] = true) :
    Slots.Regs (cx A stack c m S) C g :=
  Slots.Regs.of (x := cx A stack c m S) hC (robj h hf hl) (fun _ hp ↦ by cases hp) fun _ hp ↦ by cases hp

/-- And with it. -/
theorem regs1 (h : Hyp A stack c m S B) {g : Nat → BitVec 64} (hf : Fixed m 64 g) (hl : Lo A stack g) {t : Nat} (hs : c.start ≤ t) (ht : t < c.stop)
    (g30 : g 30 = A.out + BitVec.ofNat 64 t) {C : Cut2} (hC : regsC 64 C ros [(30, 1)] = true) : Slots.Regs (cx A stack c m S) C g := by
  refine Slots.Regs.of (x := cx A stack c m S) hC (robj h hf hl) (fun p hp ↦ ?_) fun p hp p' hp' hne ↦
    absurd ((List.mem_singleton.mp hp).trans (List.mem_singleton.mp hp').symm) hne
  rw [List.mem_singleton.mp hp]
  show WObj _ (g 30) 1
  have := h.at ht; have := h.nums; have := h.le
  rw [g30]
  refine ⟨by unfold NoWrap; omega, by decide, fun i hi ↦ ?_⟩
  obtain rfl : i = 0 := by omega
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  show c.start ≤ _ ∧ _ < min (blocks stack) c.stop
  omega

end

variable [Host] {A : EqualBlocksAt} {stack : Array K} {c : Claim} {m : MachineData} {S : Nat} {k t : Nat} {rt : Runtime}
  {tr : MachineState → (MachineState → Prop) → Prop}

/-- At a cut, for some ghosts. -/
def AtC (k : Nat) (x : Cx) (C : Cut2) (Q : (Nat → BitVec 64) → MachineData → Prop) (st : MachineState) : Prop := ∃ g, At2 k x.m0 64 x.Out noH C Q g st

/-! ## The entry -/

/-- The entry's ghosts. -/
def gE (A : EqualBlocksAt) (stack : Array K) (m : MachineData) (j : Nat) : BitVec 64 :=
  if 20 ≤ j then [A.e, A.bp, A.sl, gotAddr "bcmp", A.out, A.blk, BitVec.ofNat 64 (blocks stack)].getD (j - 20) 0 else fixedG m 64 j

theorem gE_fixed : Fixed m 64 (gE A stack m) := by
  have e : ∀ j < 18, gE A stack m j = fixedG m 64 j := fun j hj ↦ ite_eq_right (by omega)
  refine ⟨fun r ↦ (e r.idx (by cases r <;> decide)).trans (fixedG_reg _ _ r), e 16 (by decide), ?_⟩
  rw [e 17 (by decide)]
  exact BitVec.sub_add_cancel _ _

theorem gE_lo : Lo A stack (gE A stack m) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem atEntry (h : Hyp A stack c m S rt.budget) : At2 k m 64 (cx A stack c m S).Out noH cE (fun _ _ ↦ True) (gE A stack m) ⟨m, Host.addrOf k⟩ := by
  have hf := gE_fixed (A := A) (stack := stack) (m := m)
  have g5 : gE A stack m 5 = A.data := (hf.regs .rdi).trans h.rdi
  have hi := h.inv
  refine atCut (x := cx A stack c m S) h.good hf (regs0 h hf gE_lo rE) rfl rfl (Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi' ↦ ?_) (fun p hp ↦ ?_)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)) trivial
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
    have hr := (hf.regs r).symm
    cases r
    case rsp =>
      show rspOf m = gE A stack m 17 + BitVec.ofInt 64 ((64 : Nat) : Int)
      rw [BitVec.ofInt_natCast]
      exact hf.base.symm
    case rdi => exact hr.trans (BitVec.add_zero _).symm
    all_goals exact hr
  · have hw' : w ∈ (⟨0, 64, 8, .var 16⟩ : Write) :: chainW := hw
    have z : ∀ a : BitVec 64, a + BitVec.ofInt 64 0 = a := BitVec.add_zero
    have w0 : ∀ {a : BitVec 64} {v : BitVec 64} {n : Nat}, WordAt m.dmem a 8 n → v.toNat = n → i < 8 → m.dmem.get? (a + BitVec.ofNat 64 (0 + i)) = some (Sym.byteOf v i) :=
      fun hw hv hi ↦ by rw [Nat.zero_add]; exact byte_of_word hw hv hi
    have w8 : ∀ {a : BitVec 64} {v : BitVec 64} {n : Nat}, WordAt m.dmem (a + 8#64) 8 n → v.toNat = n → i < 8 → m.dmem.get? (a + BitVec.ofNat 64 (8 + i)) = some (Sym.byteOf v i) :=
      fun hw hv hi ↦ by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact byte_of_word hw hv hi
    simp only [chainW, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show m.dmem.get? (gE A stack m 17 + BitVec.ofNat 64 (64 + i)) = some (Sym.byteOf (gE A stack m 16) i)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, hf.base, hf.ret]
      refine get?_of_word (fun j hj ↦ ?_) hi'
      have := h.stk.2.2 (S + j) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
    · show m.dmem.get? (gE A stack m 5 + _) = some (Sym.byteOf (A.e + _) i)
      rw [g5, z]; exact w0 hi.data rfl hi'
    · show m.dmem.get? (A.e + _) = some (Sym.byteOf (A.bp + _) i)
      rw [z]; exact w0 hi.bp rfl hi'
    · show m.dmem.get? (A.e + _) = some (Sym.byteOf (A.sl + _) i)
      rw [z]; exact w8 hi.sl rfl hi'
    · exact w0 hi.out rfl hi'
    · exact w0 hi.blk rfl hi'
    · exact w8 (v := BitVec.ofNat 64 (blocks stack)) hi.len (Nat.mod_eq_of_lt (by have := h.nums; omega)) hi'
    · exact w0 hi.got rfl hi'
  · have hp' : p ∈ [(gotLabel "bcmp", 5)] := hp
    rw [List.mem_singleton.mp hp']
    rfl

/-- The range, in the ghosts. -/
theorem range (h : Hyp A stack c m S rt.budget) {g : Nat → BitVec 64} (hf : Fixed m 64 g) : g 4 = BitVec.ofNat 64 c.start ∧ g 3 = BitVec.ofNat 64 c.stop :=
  ⟨(hf.regs .rsi).trans (by rw [← h.rsi]; exact (BitVec.ofNat_toNat ..).symm ▸ (BitVec.setWidth_eq _).symm),
    (hf.regs .rdx).trans (by rw [← h.rdx]; exact (BitVec.ofNat_toNat ..).symm ▸ (BitVec.setWidth_eq _).symm)⟩

/-- The alias of the task's byte. -/
theorem alias_byte {g : Nat → BitVec 64} {d : MachineData} (hP : P A stack c m S t g d) : ∀ q ∈ byteA, q.1.eval (cH.envAt k g d) = (cH.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := fun q hq ↦ by
  rw [List.mem_singleton.mp hq]
  exact alias_eq (pv_add (x := 0) (a := .var 24) (hP.lo.g24.trans (BitVec.add_zero _).symm) hP.g40) (show g 30 = _ from hP.g30) (by show ((t : Nat) : Int) + 0 = ((0 + t : Nat) : Int); omega)

/-- **The entry**: to the first task. -/
theorem entry (hp : Placed EqualBlocksClosure0Closure0.code k) (h : Hyp A stack c m S rt.budget) (hl : ∀ s P, step1Acc (cx A stack c m S).Rd (cx A stack c m S).Wr Host.exe s P → tr s P) :
    Eventually tr (AtC k (cx A stack c m S) cH (P A stack c m S c.start)) ⟨m, Host.addrOf k⟩ := by
  have hA := atEntry (k := k) h
  have hf := hA.fixed
  obtain ⟨g4, g3⟩ := range h hf
  have hn := h.nums
  have hlt := h.lt
  have hR := regs0 h hf gE_lo rE
  have v := nv_not (nv_lt (E := cE.envAt k (gE A stack m) m) (a := .var 4) (b := .var 3) g4 g3 (by omega) (by omega))
  refine At2.walkR (fun s P h ↦ .step s P (hl s P h) fun _ hq ↦ .done _ hq) hp hA (hR.cutIn h.good hf) wE ⟨trivial, trivial, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exact absurd hlt (of_decide_eq_true (v.symm.trans hc.1))
  · have hK := (leafX h.good hA hR hm (edgeC_low kEH).1 lE).1 ⟨h.df, .refl _ _⟩
    have hP : P A stack c m S c.start (gOf σE (cE.envAt k (gE A stack m) m)) st1.data :=
      { lo := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, st := Nat.le_refl _, lt := hlt, keep := hK, done := fun b h1 h2 ↦ by omega, g40 := g4
        g30 := by
          refine (pv_add (x := 0) (E := cE.envAt k (gE A stack m) m) (a := .var 24) (b := .var 4) (BitVec.add_zero A.out).symm g4).trans ?_
          rw [Nat.zero_add]
        g41 := (nv_shl (E := cE.envAt k (gE A stack m) m) (a := .var 4) g4 (by decide)).trans (num_eq (Nat.mul_comm _ _)) }
    have hf' : Fixed m 64 (gOf σE (cE.envAt k (gE A stack m) m)) := hf.of_low fun j hj ↦ by
      simp only [gOf, fixed_sv (by simpa using (edgeC_low kEH).2) hj]; rfl
    exact .done _ ⟨_, edgeX (B := cH) (P' := P A stack c m S c.start) h.good hA hR hm hpc kEH lE (regs1 h hf' hP.lo hP.st hP.lt hP.g30 rH) (alias_byte hP) hP⟩

/-! ## A task's end -/

/-- **A task's byte is written**: the next task, or the epilogue. -/
theorem next (h : Hyp A stack c m S rt.budget) {C : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m 64 (cx A stack c m S).Out noH C Q g st) (hP : P A stack c m S t g st.data) (hR : Slots.Regs (cx A stack c m S) C g)
    (hr : C.rs[6]? = some (30, 1)) {T : SState} (hm : Match (C.envAt k g st.data) T st1.data) (hl : limC 64 C dirtyB dirtyF = true)
    (hb : memByte (C.envAt k g st.data) T.mem 6 (g 30) 0 = some (bit stack t)) :
    (t + 1 = c.stop → st1.pc = Host.addrOf (k + 44) → edgeC [] C cX 6 T dirtyB dirtyF [] = true → AtC k (cx A stack c m S) cX (PX A stack c m S) st1) ∧
    (t + 1 ≠ c.stop → st1.pc = Host.addrOf (k + 26) → edgeC σN C cH 6 T dirtyB dirtyF byteA = true → AtC k (cx A stack c m S) cH (P A stack c m S (t + 1)) st1) := by
  have hg := h.good
  have hlt := hP.lt
  have hn := h.nums
  have hle := h.le
  have hby : st1.data.dmem.get? (A.out + BitVec.ofNat 64 t) = some (bit stack t) := by
    have := (hm.mem 6 (g 30) 1 (by rw [show (C.envAt k g st.data).regions = C.regions g from rfl, Cut.regions_get, hr]; rfl) 0 (by decide)).trans hb
    rwa [hP.g30, BitVec.add_zero] at this
  have main : writesWithin T dirtyB = true → Keep (cx A stack c m S) st1.data ∧
      ∀ b, c.start ≤ b → b < t + 1 → st1.data.dmem.get? (A.out + BitVec.ofNat 64 b) = some (bit stack b) := fun hw ↦ by
    have hL := leafX hg hA hR hm hw hl
    refine ⟨hL.1 hP.keep, fun b h1 h2 ↦ ?_⟩
    by_cases hbt : b = t
    · rw [hbt]; exact hby
    · refine (hL.2 _ fun hn' ↦ ?_).trans (hP.done b h1 (by omega))
      have hab := h.at (t := b) (by omega)
      rcases hn' with hs | ⟨q, hq, h0, v, n, hv, hin⟩
      · exact (hg.own _ (show A.W stack c _ from ⟨by omega, by omega⟩)).2.1 (LibcWitness.scratch_scratchRet hs)
      · simp only [dirtyB, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact absurd h0 (Nat.lt_irrefl _)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr.symm.trans hv))
          have hat := h.at hlt
          rw [hP.g30, inRange_iff (by omega)] at hin
          omega
  refine ⟨fun hz hpc hok ↦ ?_, fun hz hpc hok ↦ ?_⟩
  · obtain ⟨hK, hD⟩ := main (edgeC_low hok).1
    have hf' : Fixed m 64 (gOf [] (C.envAt k g st.data)) := hA.fixed
    have hP' : PX A stack c m S (gOf [] (C.envAt k g st.data)) st1.data :=
      ⟨⟨hP.lo.g20, hP.lo.g21, hP.lo.g22, hP.lo.g23, hP.lo.g24, hP.lo.g25, hP.lo.g26⟩, hK, by rw [← hz]; exact hD⟩
    exact ⟨_, edgeX (B := cX) (P' := PX A stack c m S) hg hA hR hm hpc hok hl (regs0 h hf' hP'.1 rX) (fun q hq ↦ by cases hq) hP'⟩
  · obtain ⟨hK, hD⟩ := main (edgeC_low hok).1
    have e40 := nv_add (E := C.envAt k g st.data) (a := .var 40) hP.g40 (nv_lit 1)
    have hP' : P A stack c m S (t + 1) (gOf σN (C.envAt k g st.data)) st1.data :=
      { lo := ⟨hP.lo.g20, hP.lo.g21, hP.lo.g22, hP.lo.g23, hP.lo.g24, hP.lo.g25, hP.lo.g26⟩, st := by have := hP.st; omega, lt := by omega, keep := hK, done := hD
        g40 := e40
        g30 := by
          refine (pv_add (x := 0) (E := C.envAt k g st.data) (a := .var 24) (hP.lo.g24.trans (BitVec.add_zero _).symm) e40).trans ?_
          rw [Nat.zero_add]
        g41 := (nv_add (E := C.envAt k g st.data) (nv_lit 8192) (b := .var 41) hP.g41).trans (num_eq (by omega)) }
    have hf' : Fixed m 64 (gOf σN (C.envAt k g st.data)) := hA.fixed.of_low fun j hj ↦ by
      simp only [gOf, fixed_sv (by simpa using (edgeC_low hok).2) hj]; rfl
    exact ⟨_, edgeX (B := cH) (P' := P A stack c m S (t + 1)) hg hA hR hm hpc hok hl (regs1 h hf' hP'.lo hP'.st hP'.lt hP'.g30 rH) (alias_byte hP') hP'⟩

/-- The test for the last task. -/
theorem last_ev (h : Hyp A stack c m S rt.budget) {C : Cut2} {g : Nat → BitVec 64} {d : MachineData} (hf : Fixed m 64 g) (hP : P A stack c m S t g d) :
    (SBool.cmp .eq .W64 (.var 3) (.bin .add .W64 (.var 40) (.lit 1))).eval (C.envAt k g d) = decide (c.stop = t + 1) :=
  nv_eq (a := .var 3) (range h hf).2 (nv_add (a := .var 40) hP.g40 (nv_lit 1)) (by have := h.nums; omega) (by have := h.nums; have := hP.lt; omega)

omit [Host] in
/-- `sete %al` after the test of EAX, as a byte. -/
theorem sete_byte (x : BitVec 64) : Sym.byteOf (UnOp.apply .trunc .W8 (BinOp.apply .merge .W8 x (if CmpOp.apply .eq .W32 (BinOp.apply .and .W32 x x) 0 then 1 else 0))) 0 =
    if x.setWidth 32 = 0 then 1 else 0 := by
  have h : CmpOp.apply .eq .W32 (BinOp.apply .and .W32 x x) 0 = decide (x.setWidth 32 = 0) := by
    rw [Bool.eq_iff_iff]; simp [CmpOp.apply, BinOp.apply, low, ext, Width.bits]
  have hy : ∀ y : BitVec 64, y.toNat < 256 → Sym.byteOf (UnOp.apply .trunc .W8 (BinOp.apply .merge .W8 x y)) 0 = UInt8.ofNat y.toNat := fun y hy ↦ by
    have e : (x.replaceLow (low .W8 y)).setWidth 8 = low .W8 y := by
      refine BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_
      simp only [BitVec.replaceLow, BitVec.append_eq, BitVec.getLsbD_setWidth, show i < 64 by omega, hi, decide_true, Bool.true_and]
      exact (BitVec.getLsbD_append ..).trans (ite_eq_left hi)
    show UInt8.ofNat ((((x.replaceLow (low .W8 y)).setWidth 8).setWidth 64).toNat / 2 ^ (8 * 0)) = _
    rw [e, show (8 * 0) = 0 from rfl, Nat.pow_zero, Nat.div_one]
    simp only [low, Width.bits, BitVec.toNat_setWidth]
    congr 1; omega
  rw [h]
  by_cases hx : x.setWidth 32 = 0
  · simp only [hx, decide_true, ite_true]; exact hy 1 (by decide)
  · simp only [hx, decide_false, Bool.false_eq_true, ite_false]; exact hy 0 (by decide)

/-- **Back from `bcmp`**: the task's byte. -/
theorem back (hp : Placed EqualBlocksClosure0Closure0.code k) (h : Hyp A stack c m S rt.budget) (hl : ∀ s P, step1Acc (cx A stack c m S).Rd (cx A stack c m S).Wr Host.exe s P → tr s P)
    {st : MachineState} (hA : AtC k (cx A stack c m S) cR (PR A stack c m S t) st) : Eventually tr (fun st ↦ (t + 1 = c.stop ∧ AtC k (cx A stack c m S) cX (PX A stack c m S) st) ∨
      (t + 1 ≠ c.stop ∧ AtC k (cx A stack c m S) cH (P A stack c m S (t + 1)) st)) st := by
  obtain ⟨g, hA⟩ := hA
  obtain ⟨hP, h50⟩ := hA.p
  have hf : Fixed m 64 g := hA.fixed
  have hR := regs1 h hf hP.lo hP.st hP.lt hP.g30 rR
  have v := last_ev (k := k) (C := cR) h hf hP
  have hb : ∀ T : SState, T.mem = wR.S0.mem → memByte (cR.envAt k g st.data) T.mem 6 (g 30) 0 = some (bit stack t) := fun T hT ↦ by
    rw [hT, h50]
    exact congrArg some (sete_byte (g 50))
  refine At2.walkR (fun s P h ↦ .step s P (hl s P h) fun _ hq ↦ .done _ hq) hp hA (hR.cutIn h.good hf) wR ⟨trivial, trivial, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hz : t + 1 = c.stop := (of_decide_eq_true (v.symm.trans hc.1)).symm
    exact .done _ (.inl ⟨hz, (next h hA hP hR rfl hm lR (hb _ rfl)).1 hz hpc kRX⟩)
  · have hz : t + 1 ≠ c.stop := fun e ↦ of_decide_eq_false (v.symm.trans hc.1) e.symm
    exact .done _ (.inr ⟨hz, (next h hA hP hR rfl hm lR (hb _ rfl)).2 hz hpc kRH⟩)

/-! ## The call of `bcmp` -/

/-- The bytes of a block are read by the claim. -/
theorem block_reads (h : Hyp A stack c m S rt.budget) {b : Nat} (hb : b < blocks stack) : NoWrap (A.blk + BitVec.ofNat 64 (8192 * b)) 8192 ∧
    ∀ q, InRange (A.blk + BitVec.ofNat 64 (8192 * b)) 8192 q → A.Reads stack q := by
  have hn := h.nums.2.2
  have hs : 1024 * b + 1024 ≤ stack.size := by unfold blocks at hb; omega
  have e : (A.blk + BitVec.ofNat 64 (8192 * b)).toNat = A.blk.toNat + 8192 * b := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨by unfold NoWrap; omega, fun q hq ↦ .inr (.inr (.inr (.inr (.inl ?_))))⟩
  have h2 : A.blk.toNat + 8 * stack.toList.length ≤ 2 ^ 64 := h.inv.ks.1
  rw [Array.length_toList] at h2
  rw [inRange_iff (by omega)] at hq
  exact (inRange_iff h2).2 (by omega)

/-- **The call**: the blocks `t` and `t - 1` are compared. -/
theorem call (h : Hyp A stack c m S rt.budget) (hms : ∀ s P, MemCallIn rt.loose (cx A stack c m S).Rd (cx A stack c m S).Wr s P → tr s P) {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : At2 k m 64 (cx A stack c m S).Out noH cH (P A stack c m S t) g st) (h0 : 0 < t)
    (hm : Match (cH.envAt k g st.data) wH.S2 st1.data) (hpc : Stop.Ok (cH.envAt k g st.data) k st1 (.call "bcmp" 41)) :
    Eventually tr (AtC k (cx A stack c m S) cR (PR A stack c m S t)) st1 := by
  have hg := h.good
  have hP := hA.p
  have hf : Fixed m 64 g := hA.fixed
  have hR := regs1 h hf hP.lo hP.st hP.lt hP.g30 rH
  have hn := h.nums; have hle := h.le; have hlt := hP.lt; have hroom := h.room
  have hsp : S ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := hg.rsp
  have hfb : (g 17).toNat + 64 = (rspOf m).toNat := hg.fb hf
  have hww : writesWithin wH.S2 dirtyF = true := by
    have := kC; unfold callOk2 at this
    simp only [Bool.and_eq_true] at this
    exact this.1.1.1.1.2
  have hK : Keep (cx A stack c m S) st1.data := (leafX hg hA hR hm hww lH').1 hP.keep
  have hL := (leafX hg hA hR hm hww lH').2
  have hD : ∀ b, c.start ≤ b → b < t → st1.data.dmem.get? (A.out + BitVec.ofNat 64 b) = some (bit stack b) := fun b h1 h2 ↦ by
    refine (hL _ fun hn' ↦ ?_).trans (hP.done b h1 h2)
    have hab := h.at (t := b) (by omega)
    rcases hn' with hs | ⟨q, hq, h0, -⟩
    · exact (hg.own _ (show A.W stack c _ from ⟨by omega, by omega⟩)).2.1 (LibcWitness.scratch_scratchRet hs)
    · rw [List.mem_singleton.mp hq] at h0
      exact absurd h0 (Nat.lt_irrefl _)
  have hk1 : Kept m.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  -- the registers
  have r1 : rspOf st1.data = g 17 := (hm.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have r2 : reg st1.data .rdi = A.blk + BitVec.ofNat 64 (8192 * t) := (hm.regs .rdi (.bin .add .W64 (.var 41) (.var 25)) rfl).trans (by
    show BinOp.apply .add .W64 (g 41) (g 25) = _
    rw [hP.g41, hP.lo.g25]; simp only [BinOp.apply, low_W64, ext_W64, BitVec.add_comm])
  have a64 : ∀ x y, BinOp.apply .add .W64 x y = x + y := fun x y ↦ by simp only [BinOp.apply, low_W64, ext_W64]
  have r3 : reg st1.data .rsi = A.blk + BitVec.ofNat 64 (8192 * (t - 1)) := 
      (hm.regs .rsi (.bin .add .W64 (.lit 18446744073709543424) (.bin .add .W64 (.var 25) (.var 41))) rfl).trans (by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709543424) (BinOp.apply .add .W64 (g 25) (g 41)) = _
    rw [hP.g41, hP.lo.g25, show 8192 * t = 8192 * (t - 1) + 8192 by omega, BitVec.ofNat_add, a64, a64]
    generalize BitVec.ofNat 64 (8192 * (t - 1)) = y
    bv_omega)
  have r4 : (reg st1.data .rdx).toNat = 8192 := (congrArg BitVec.toNat (hm.regs .rdx (.lit 8192) rfl)).trans rfl
  -- the callee's stack
  have scR : ∀ n ≤ rt.budget, ∀ q, scratchRet st1.data n q ↔ (g 17).toNat - n ≤ q.toNat ∧ q.toNat < (g 17).toNat + 8 := fun n hn q ↦ by
    rw [KeccakGkr.scratchRet_iff (by rw [r1]; omega) (by rw [r1]; omega), r1]
  have sc : ∀ q, scratch st1.data rt.budget q ↔ (g 17).toNat - rt.budget ≤ q.toNat ∧ q.toNat < (g 17).toNat := fun q ↦ by
    rw [KeccakGkr.scratch_iff (by rw [r1]; omega), r1]
  have scIn : ∀ q, scratchRet st1.data rt.budget q → scratchRet m S q := fun q hq ↦ by
    rw [scR _ (Nat.le_refl _)] at hq
    exact (hg.scrR q).2 (by show (rspOf m).toNat - S ≤ _ ∧ _ < (rspOf m).toNat + 8; omega)
  have hmap : ∀ q, scratchRet m S q → (st1.data.dmem.get? q).isSome := fun q hq ↦ hk1 _ (LocalJob.mapped_at h.stk.2.2 hq)
  have rmap : ∀ q, A.Reads stack q → (st1.data.dmem.get? q).isSome := fun q hq ↦ by rw [hK.read hg hq]; exact (hg.reads q hq).1
  obtain ⟨n1, R1⟩ := block_reads h (b := t) (by omega)
  obtain ⟨n2, R2⟩ := block_reads h (b := t - 1) (by omega)
  have inr : ∀ {a : BitVec 64}, NoWrap a 8192 → ∀ i < 8192, InRange a 8192 (a + BitVec.ofNat 64 i) := fun hw i hi ↦ by
    unfold NoWrap at hw; rw [InRange, toNat_add_ofNat_sub _ (by omega)]; exact hi
  have hpre : BcmpPre rt.budget st1.data := by
    refine ⟨⟨by rw [r1]; omega, by rw [r1]; omega, fun i hi ↦ hmap _ (scIn _ ?_)⟩, ?_, ?_, ?_, ?_⟩
    · unfold scratchRet; rw [InRange, toNat_add_ofNat_sub _ (by omega)]; exact hi
    · rw [r2, r4]; exact fun i hi ↦ rmap _ (R1 _ (inr n1 i hi))
    · rw [r3, r4]; exact fun i hi ↦ rmap _ (R2 _ (inr n2 i hi))
    · rw [r2, r4]; exact n1
    · rw [r3, r4]; exact n2
  have hcr : CallRule st1.data := ⟨by rw [r1]; have := h.al; omega, hm.df.trans hP.keep.1⟩
  have hspec : SpecR tr (Kraken.label! "bcmp") (fun d ↦ d = st1.data) (fun m m' ↦ BcmpPost rt.budget m m' ∧ m'.df = false) := by
    rintro d rfl
    refine .step _ (RetOf (fun m m' ↦ BcmpPost rt.budget m m' ∧ m'.df = false) st1.data) (hms _ _ (.inr (.inr (.inr ⟨rt.budget, Nat.le_refl _, rfl, hpre, hcr,
      fun q hq ↦ ?_, fun q hq ↦ .inr (scIn q (LibcWitness.scratch_scratchRet hq)), fun _ h ↦ h⟩)))) fun st2 hst2 ↦ .done _ hst2
    simp only [r2, r3, r4] at hq
    rcases hq with hq | hq | hq
    · exact .inl (R1 q hq)
    · exact .inl (R2 q hq)
    · exact .inr (.inr (scIn q hq))
  have gj : ∀ (d2 : MachineData) (j : Nat), j ≠ 50 → gC [] [(.rax, 50)] [] (cH.envAt k g st.data) d2 j = g j := fun d2 j hj ↦ by
    unfold gC
    rw [List.find?_cons_of_neg (by simpa using Ne.symm hj)]
    rfl
  refine (At2.callR (B := cR) (σ := []) (res := [(.rax, 50)]) (resM := []) (p := 7) (lim := dirtyF) (clim := []) (cp := []) (H' := noH)
    (P' := PR A stack c m S t) (Rc := scratch st1.data rt.budget) hA hm hpc hspec rfl rfl kC fun st2 ⟨⟨q1, q2, q3⟩, q4⟩ ↦ ?_).monoR fun _ h ↦ ⟨_, h⟩
  refine ⟨⟨fun q hq ↦ q2 q fun hs ↦ hq (.inr (.inl hs)), fun q hs ↦ .inl (.inr ?_), fun r b n hr i hi hs ↦ ?_, q3.2, q3.1⟩, fun c hc ↦ (by cases hc),
    fresh2_none (by decide), fun q hq ↦ ?_, fun q hq ↦ (by cases hq), fun a ha ↦ ?_, ?_, ?_⟩
  · rw [sc] at hs
    show (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat + 64 < (rspOf m).toNat
    omega
  · have hsr := scIn _ (LibcWitness.scratch_scratchRet hs)
    rcases hR.get hr with ⟨-, rfl, rfl⟩ | ⟨-, -, -, hO⟩ | ⟨-, -, -, hO⟩
    · have e1 := (hg.frameB hf (i := i) hi).2
      rw [sc, e1] at hs
      omega
    · exact (hg.read _ (hO.2.2 i hi)).2 hsr
    · exact (hg.own _ (hO.2.2 i hi)).2.1 hsr
  · have hq' : q ∈ byteA := hq
    rw [List.mem_singleton.mp hq']
    exact alias_eq (pv_add (x := 0) (a := .var 24) ((gj st2.data 24 (by decide)).trans (hP.lo.g24.trans (BitVec.add_zero _).symm)) ((gj st2.data 40 (by decide)).trans hP.g40))
      ((gj st2.data 30 (by decide)).trans hP.g30) (by show ((t : Nat) : Int) + 0 = ((0 + t : Nat) : Int); omega)
  · exact ha.elim (fun ha ↦ .inl (covered_all (gC_gok _ _ _ _ _) kD ha)) fun ha ↦ ha.elim
  · refine { lo := ⟨(gj _ 20 (by decide)).trans hP.lo.g20, (gj _ 21 (by decide)).trans hP.lo.g21, (gj _ 22 (by decide)).trans hP.lo.g22,
               (gj _ 23 (by decide)).trans hP.lo.g23, (gj _ 24 (by decide)).trans hP.lo.g24, (gj _ 25 (by decide)).trans hP.lo.g25, (gj _ 26 (by decide)).trans hP.lo.g26⟩
             st := hP.st, lt := hP.lt, g30 := (gj _ 30 (by decide)).trans hP.g30, g40 := (gj _ 40 (by decide)).trans hP.g40, g41 := (gj _ 41 (by decide)).trans hP.g41
             keep := ⟨q4, fun q hq ↦ (q2 q fun hs ↦ hq (.inl ?_)).trans (hK.2 q hq)⟩, done := fun b h1 h2 ↦ (q2 _ fun hs ↦ ?_).trans (hD b h1 h2) }
    · rw [sc] at hs
      exact (hg.scr q).2 (by show (rspOf m).toNat - S ≤ _ ∧ _ < (rspOf m).toNat; omega)
    · have hab := h.at (t := b) (by omega)
      exact (hg.own _ (show A.W stack c _ from ⟨by omega, by omega⟩)).2.1 (scIn _ (LibcWitness.scratch_scratchRet hs))
  · have ks : ProverAsm.Statement.Commit.KsAt st1.data.dmem A.blk stack.toList :=
      ChunkWalk.ks_agree (fun q hq ↦ hK.read hg (.inr (.inr (.inr (.inr (.inl (by simpa using hq))))))) h.inv.ks
    rw [bit_eq ks h0 (by omega), ← r2, ← r3, ← r4]
    have e : ∀ {p q : Prop} [Decidable p] [Decidable q], (p ↔ q) → (if p then (1 : UInt8) else 0) = if q then 1 else 0 := fun h ↦ by simp only [h]
    exact e q1.symm

/-! ## The loop, and the return -/

/-- **A task.** -/
theorem turn (hp : Placed EqualBlocksClosure0Closure0.code k) (h : Hyp A stack c m S rt.budget) (hl : ∀ s P, step1Acc (cx A stack c m S).Rd (cx A stack c m S).Wr Host.exe s P → tr s P)
    (hms : ∀ s P, MemCallIn rt.loose (cx A stack c m S).Rd (cx A stack c m S).Wr s P → tr s P) {st : MachineState} (hA : AtC k (cx A stack c m S) cH (P A stack c m S t) st) :
    Eventually tr (fun st ↦ (t + 1 = c.stop ∧ AtC k (cx A stack c m S) cX (PX A stack c m S) st) ∨
      (t + 1 ≠ c.stop ∧ AtC k (cx A stack c m S) cH (P A stack c m S (t + 1)) st)) st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have hf : Fixed m 64 g := hA.fixed
  have hn := h.nums; have hle := h.le; have hlt := hP.lt
  have hR := regs1 h hf hP.lo hP.st hP.lt hP.g30 rH
  have v := last_ev (k := k) (C := cH) h hf hP
  have vn := nv_not (nv_lt (E := cH.envAt k g st.data) (a := .var 40) (b := .var 26) hP.g40 hP.lo.g26 (by omega) (by omega))
  have v0 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 40) (.var 40)) (.lit 0)).eval (cH.envAt k g st.data) = decide (t = 0) :=
    nv_eq ((show BinOp.apply .and .W64 (g 40) (g 40) = g 40 by simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]).trans hP.g40) (nv_lit 0) (by omega) (by decide)
  have hb : t = 0 → ∀ T : SState, T.mem = wH.S0.mem → memByte (cH.envAt k g st.data) T.mem 6 (g 30) 0 = some (bit stack t) := fun e T hT ↦ by
    rw [hT, e, bit_zero]; exact congrArg some (by decide : Sym.byteOf (BitVec.ofNat 64 0) 0 = 0)
  refine At2.walkR (fun s P h ↦ .step s P (hl s P h) fun _ hq ↦ .done _ hq) hp hA (hR.cutIn h.good hf) wH ⟨trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hz : t + 1 = c.stop := (of_decide_eq_true (v.symm.trans hc.1)).symm
    have ht : t = 0 := of_decide_eq_true (v0.symm.trans hc.2.1)
    exact .done _ (.inl ⟨hz, (next h hA hP hR rfl hm lH (hb ht _ rfl)).1 hz hpc kHX⟩)
  · have hz : t + 1 ≠ c.stop := fun e ↦ of_decide_eq_false (v.symm.trans hc.1) e.symm
    have ht : t = 0 := of_decide_eq_true (v0.symm.trans hc.2.1)
    exact .done _ (.inr ⟨hz, (next h hA hP hR rfl hm lH (hb ht _ rfl)).2 hz hpc kHH⟩)
  · exact absurd (by omega : t < blocks stack) (of_decide_eq_true (vn.symm.trans hc.1))
  · have ht : ¬ t = 0 := of_decide_eq_false (v0.symm.trans hc.2.1)
    exact (call h hms hA (by omega) hm hpc).bindR fun _ h1 ↦ back hp h hl h1

/-- **The tasks from `t` on.** -/
theorem loop (hp : Placed EqualBlocksClosure0Closure0.code k) (h : Hyp A stack c m S rt.budget) (hl : ∀ s P, step1Acc (cx A stack c m S).Rd (cx A stack c m S).Wr Host.exe s P → tr s P)
    (hms : ∀ s P, MemCallIn rt.loose (cx A stack c m S).Rd (cx A stack c m S).Wr s P → tr s P) : ∀ (r t : Nat), t + r = c.stop → ∀ {st : MachineState},
    AtC k (cx A stack c m S) cH (P A stack c m S t) st → Eventually tr (AtC k (cx A stack c m S) cX (PX A stack c m S)) st
  | 0, t, hr, st, ⟨g, hA⟩ => by have := hA.p.lt; omega
  | r + 1, t, hr, st, hA => (turn hp h hl hms hA).bindR fun _ h1 ↦ h1.elim (fun h1 ↦ .done _ h1.2) fun h1 ↦ loop hp h hl hms r (t + 1) (by omega) h1.2

/-- **The return.** -/
theorem leave (hp : Placed EqualBlocksClosure0Closure0.code k) (h : Hyp A stack c m S rt.budget) (hl : ∀ s P, step1Acc (cx A stack c m S).Rd (cx A stack c m S).Wr Host.exe s P → tr s P)
    {st : MachineState} (hA : AtC k (cx A stack c m S) cX (PX A stack c m S) st) :
    Eventually tr (RetOf (fun m m' ↦ SameOutside (A.eff stack c m.dmem) m'.dmem (scratch m S) ∧ Saved m m' ∧ m'.df = false) m) st := by
  obtain ⟨g, hA⟩ := hA
  obtain ⟨hlo, hK, hD⟩ := hA.p
  have hg := h.good
  have hf : Fixed m 64 g := hA.fixed
  have hn := h.nums; have hle := h.le
  have hR := regs0 h hf hlo rX
  refine At2.walkR (fun s P h ↦ .step s P (hl s P h) fun _ hq ↦ .done _ hq) hp hA (hR.cutIn hg hf) wX ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨e1, e2, e3, -⟩ := hA.exit hm hpc kX
  have hw : writesWithin wX.S0 dirtyF = true := by have := kX; simp only [exitOk, Bool.and_eq_true] at this; exact this.2
  have hL := leafX hg hA hR hm hw lX
  have hK1 := hL.1 hK
  refine .done _ ⟨e1, e2, fun q hq ↦ ?_, e3, hK1.1⟩
  by_cases hwq : A.W stack c q
  · rw [(get?_eff hn.2.1 c m.dmem q).1 hwq]
    have e : A.out + BitVec.ofNat 64 (q - A.out).toNat = q := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have h1 := hD (q - A.out).toNat hwq.1 (by have := hwq.2; omega)
    rw [e] at h1
    refine (hL.2 q fun hn' ↦ ?_).trans h1
    rcases hn' with hs | ⟨p, hp, h0, -⟩
    · exact hq hs
    · rw [List.mem_singleton.mp hp] at h0
      exact absurd h0 (Nat.lt_irrefl _)
  · rw [(get?_eff hn.2.1 c m.dmem q).2 hwq]
    exact hK1.2 q fun hn' ↦ hn'.elim hq hwq

public section

omit [Host] in
/-- **`equal_blocks`' trampoline meets its contract**: each claim writes the bytes of its tasks, and no claim stops. -/
theorem equalBlocks_run [Host] : EqualBlocksRun := by
  intro k hp rt S T vt cell A stack Stp hS c hc m hpre _
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, -, h10⟩ := hpre
  have h : Hyp A stack c m S rt.budget := ⟨hc.1, hc.2.1, h1, h2, h3, h4, h5, h6, h8, h10, hS⟩
  have he : (Kraken.label! equalBlocksLabel : Int64) = Host.addrOf k := hp.label (j := 0) rfl
  have hl : ∀ s P, step1Acc (cx A stack c m S).Rd (cx A stack c m S).Wr Host.exe s P → RunStepIn Host.exe rt.loose (cx A stack c m S).Rd (cx A stack c m S).Wr s P :=
    fun s P hs ↦ .inl (step1Acc_iff.mp hs)
  have run := (entry hp h hl).bindR fun _ hA ↦ (loop hp h hl (fun _ _ ↦ .inr) (c.stop - c.start) c.start (by have := hc.1; omega) hA).bindR fun _ hA ↦ leave hp h hl hA
  rw [← he] at run
  exact run.monoR fun _ ↦ .inl

#guard_axioms equalBlocks_run

end

end ProverX64V3Clmul.Whir.EqualBlocks
