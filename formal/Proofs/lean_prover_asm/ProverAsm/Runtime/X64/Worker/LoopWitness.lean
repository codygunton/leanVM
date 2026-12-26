module

public import ProverAsm.Runtime.X64.Worker.LoopHost
public import ProverAsm.Runtime.X64.Worker.Parked

/-!
# The wait loop's premises can hold together

`loop_ready`: on `LoopHost.host`, which places the pinned `worker_main`, one state meets ALL that the loop's theorems
ask (`Ctx`, with `Setting`, `LoopShares` and `Ranges`) and stands at the loop's first cut: worker `1` of `2`, a pool
with its array, its `Thread` with one reference of the others, a stack, no live heap block. `loop_goes`: so `loop_turn`
applies to it, and the stub returns from `drain` to the loop. `others_same`: `Others` allows the others to do nothing,
so the theorems speak of at least one run.

What this does NOT show: that the state is the end of a start on this host, nor any fact of the real `drain`, of the
dispatcher or of a linked program. The C library is not code here; its runtime's invariant is `True`.
-/

namespace ProverAsm.Runtime.Worker.Loop.Witness

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Worker ProverAsm.Runtime.Hrk
open ProverX64V3Clmul.Pool.Closure0Closure1Closure12 (code)

@[expose] public section

/-- The words that are not `0`, each an address, a size and a value: `CURRENT`, `WORKER_ID` and `IN_TASK` in the block
at `0x1000`; the array's address and length in the pool at `0x2000`; the count of the `Thread` at `0x2400`; in the frame
at `0x3488` the number, `CURRENT`'s address and three times the number. -/
def words : List (Nat × Nat × Nat) :=
  [(0x1910, 8, 0x2410), (0x1920, 8, 1), (0x1930, 1, 1), (0x2240, 8, 0x2300), (0x2248, 8, 2), (0x2400, 8, 3),
    (0x3498, 8, 1), (0x34A0, 8, 0x1910), (0x34C8, 8, 3)]

/-- What the `j`-th GOT slot holds. -/
def slotVal (j : Nat) : Nat := (Kraken.label! (runtimeSyms.getD j "")).toBitVec.toNat

def byteAt (k : Nat) : UInt8 :=
  if 0x100 ≤ k ∧ k < 0x168 then UInt8.ofNat (slotVal ((k - 0x100) / 8) / 256 ^ ((k - 0x100) % 8))
  else match words.find? fun w ↦ decide (w.1 ≤ k) && decide (k < w.1 + w.2.1) with
    | some w => UInt8.ofNat (w.2.2 / 256 ^ (k - w.1))
    | none => 0

/-- The memory: `0x4000` bytes from `0`. -/
def mem : DataMem := writeBytes ∅ 0#64 byteAt 0x4000

/-- The state at `worker_main`'s entry: only its RSP is used. -/
def e0 : MachineData where
  regs := { rsp := 0x3508 }

/-- The registers at the loop's first cut. -/
def m : MachineData where
  regs := { rsp := 0x3490, r14 := 0x2000, r15 := 0x34B0, rbx := .ofBitVec (Kraken.label! "syscall").toBitVec,
            rbp := .ofBitVec (Kraken.label! "__errno_location").toBitVec }
  dmem := mem

/-- The runtime: it owns every byte from `0x10000`, no block is live, and it names no thread. -/
def σ : RtState := ⟨fun p ↦ 0x10000 ≤ p.toNat, [], fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- The runtime whose invariant says only that the state names no thread. -/
def rt : Runtime where
  budget := 0
  current := 0
  pre _ := True
  Inv σ _ := σ.tls = fun _ ↦ 0
  inv_frame _ _ _ h _ := h
  inv_rec _ _ h i _ hi := absurd (congrFun h i) hi
  inv_tls _ _ _ h _ i hi := absurd (congrFun h i) hi

/-- No key is live; a thread's `errno` is at its block. -/
def Pk : PthreadKeys := ⟨fun _ _ _ ↦ False, id, fun _ _ _ _ h _ ↦ h⟩

def cellL : List (BitVec 64 × Nat) := [(0x1920#64, 8), (0x1930#64, 1), (0x1910#64, 8)]
def stkL : List (BitVec 64 × Nat) := [(0x3408#64, 264)]
def roL : List (BitVec 64 × Nat) := [(0x2240#64, 16), (0x2410#64, 24)]
def atomL : List (BitVec 64 × Nat) :=
  [(0x2000#64, 8), (0x2328#64, 1), (0x2400#64, 8), (0x2428#64, 4), (0x2100#64, 8), (0x2180#64, 8), (0x900#64, 8)]

/-- The worker's memory: its cells and its stack. -/
def M : BitVec 64 → Prop := InWords (cellL ++ stkL)

/-- The hand. -/
def H : Hand Nat := loopHand (fun _ ↦ False) (InWords roL) 0x2000#64 0x2328#64 0x2400#64

/-- The thread at the loop's first cut, `worker_main` placed at `k`. -/
def start (k : Nat) : OneThread Nat := ⟨⟨m, Host.addrOf (k + 51)⟩, σ, M, 1, fun _ ↦ False, fun _ ↦ False⟩

/-- No range of `A` meets one of `B`. -/
def offAll (A B : List (BitVec 64 × Nat)) : Bool :=
  A.all fun a ↦ B.all fun b ↦ decide (a.1.toNat + a.2 ≤ b.1.toNat) || decide (b.1.toNat + b.2 ≤ a.1.toNat)

/-- The ranges lie in `[lo, hi)`. -/
def within (lo hi : Nat) (A : List (BitVec 64 × Nat)) : Bool :=
  A.all fun a ↦ decide (lo ≤ a.1.toNat) && decide (a.1.toNat + a.2 ≤ hi)

end

public section

theorem within_nat {lo hi : Nat} {A : List (BitVec 64 × Nat)} (h : within lo hi A = true) (hh : hi ≤ 2 ^ 64)
    {q : BitVec 64} (hq : InWords A q) : ∃ a ∈ A, a.1.toNat ≤ q.toNat ∧ q.toNat < a.1.toNat + a.2 ∧
      lo ≤ q.toNat ∧ q.toNat < hi := by
  obtain ⟨a, ha, hq⟩ := hq
  have h1 := List.all_eq_true.mp h a ha
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  rw [Sym.inRange_iff (by omega)] at hq
  exact ⟨a, ha, hq.1, hq.2, by omega, by omega⟩

theorem off {A B : List (BitVec 64 × Nat)} (h : offAll A B = true) (hA : within 0 0x4000 A = true)
    (hB : within 0 0x4000 B = true) {q : BitVec 64} (h1 : InWords A q) (h2 : InWords B q) : False := by
  obtain ⟨a, ha, h3, h4, -⟩ := within_nat hA (by decide) h1
  obtain ⟨b, hb, h5, h6, -⟩ := within_nat hB (by decide) h2
  have := List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  omega

theorem mem_get {p : BitVec 64} (h : p.toNat < 0x4000) : mem.get? p = some (byteAt p.toNat) := by
  have e : (p - 0#64).toNat = p.toNat := by rw [BitVec.sub_zero]
  rw [mem, get?_writeBytes _ _ _ _ _ (by decide), e, ite_eq_left h]

theorem word {a : BitVec 64} {n v : Nat} (ha : a.toNat + n ≤ 0x4000) (hv : v < 256 ^ n)
    (h : ∀ i < n, byteAt (a.toNat + i) = UInt8.ofNat (v / 256 ^ i)) : WordAt mem a n v :=
  wordAt_of_digits hv fun i hi ↦ by
    have e : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := Sym.toNat_add_ofNat _ _ (by omega)
    rw [mem_get (by omega), e, h i hi]

/-! ## The places -/

theorem ws_eq : ws 0x1000#64 = cellL := by
  unfold ws
  rw [host_wid, host_itk, host_cur]
  rfl

theorem shared_eq : shared 0x2000#64 0x2328#64 0x2400#64 = atomL := by
  unfold shared
  rw [host_key]
  rfl

theorem frame_eq : frameOf e0 128 = 0x3488#64 := by decide

theorem stk_of {q : BitVec 64} (h : scratchRet e0 (128 + 128) q) : InWords stkL q := by
  have e : rspOf e0 - BitVec.ofNat 64 (128 + 128) = 0x3408#64 := by decide
  unfold scratchRet at h
  rw [e] at h
  exact ⟨_, List.mem_singleton_self _, h⟩

theorem M_nat {q : BitVec 64} (h : M q) : 0x168 ≤ q.toNat ∧ q.toNat < 0x4000 :=
  (within_nat (lo := 0x168) (by decide +kernel) (by decide) h).elim fun _ h ↦ h.2.2.2
theorem ro_nat {q : BitVec 64} (h : InWords roL q) : 0x168 ≤ q.toNat ∧ q.toNat < 0x4000 :=
  (within_nat (lo := 0x168) (by decide +kernel) (by decide) h).elim fun _ h ↦ h.2.2.2
theorem atom_nat {q : BitVec 64} (h : InWords atomL q) : 0x168 ≤ q.toNat ∧ q.toNat < 0x4000 :=
  (within_nat (lo := 0x168) (by decide +kernel) (by decide) h).elim fun _ h ↦ h.2.2.2

theorem atom_iff {q : BitVec 64} : H.atom q ↔ InWords atomL q := by
  show InWords (shared 0x2000#64 0x2328#64 0x2400#64) q ↔ _
  rw [shared_eq]

/-! ## The runtime -/

theorem got_idx : ∀ l ∈ runtimeSyms, runtimeSyms.idxOf l < 13 ∧ runtimeSyms.getD (runtimeSyms.idxOf l) "" = l := by
  decide +kernel

theorem got_byte {l : Label} (h : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    (gotAddr l + BitVec.ofNat 64 i).toNat = 0x100 + 8 * runtimeSyms.idxOf l + i := by
  have h1 := host_got l h
  have h2 := (got_idx l h).1
  rw [Sym.toNat_add_ofNat _ _ (by omega), h1]

/-- The GOT slots are below `0x168`. -/
theorem got_apart {q : BitVec 64} (h : 0x168 ≤ q.toNat) : GotApart q 1 := fun l hl i hi hin ↦ by
  have h1 := (got_idx l hl).1
  have h2 := q.isLt
  rw [Sym.inRange_iff (by omega), got_byte hl hi] at hin
  omega

theorem slot_word {l : Label} (h : l ∈ runtimeSyms) :
    WordAt mem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat := by
  obtain ⟨h1, h2⟩ := got_idx l h
  refine wordAt_of_digits (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)) fun i hi ↦ ?_
  rw [mem_get (by rw [got_byte h hi]; omega), got_byte h hi, byteAt, ite_eq_left ⟨by omega, by omega⟩, slotVal,
    show (0x100 + 8 * runtimeSyms.idxOf l + i - 0x100) / 8 = runtimeSyms.idxOf l by omega,
    show (0x100 + 8 * runtimeSyms.idxOf l + i - 0x100) % 8 = i by omega, h2]

theorem rtAt : RtAt rt σ mem := by
  refine ⟨rfl, ⟨fun _ hb ↦ (nomatch hb), List.Pairwise.nil, fun _ hb ↦ (nomatch hb)⟩, fun l hl ↦ ⟨slot_word hl, ?_,
    fun i hi ho ↦ ?_⟩, fun _ hb ↦ (nomatch hb), gotPairwise_of (base := 0x100) host_got⟩
  · have h1 := host_got l hl
    have h2 := (got_idx l hl).1
    unfold NoWrap
    omega
  · have h2 := (got_idx l hl).1
    change 0x10000 ≤ (gotAddr l + BitVec.ofNat 64 i).toNat at ho
    rw [got_byte hl hi] at ho
    omega

/-- **The others may do nothing.** -/
theorem others_same {c : OneThread Nat} (h : RtAt rt c.rt c.st.data.dmem) : Others rt Pk H c c :=
  ⟨rfl, rfl, h, fun _ _ ↦ rfl, ⟨Nat.le_refl _, fun _ h ↦ h, fun _ _ h ↦ h⟩, fun _ _ h ↦ h, fun _ h _ ↦ h,
    fun _ _ h ↦ h, rfl, rfl, fun _ _ h ↦ h⟩

/-! ## The premises -/

theorem shares : LoopShares H 0x2000#64 0x2328#64 0x2400#64 := by
  refine loopHand_shares (fun r hr q hq ↦ ?_) ?_ ?_ (by decide)
  · exact got_apart (atom_nat (shared_eq ▸ ⟨r, hr, hq⟩)).1
  · rw [shared_eq]
    unfold Apart
    decide +kernel
  · rw [host_key]
    decide

theorem setting : Setting rt Pk H (Others rt Pk H) M where
  pre _ := trivial
  others _ _ _ h := h
  ro q hq := ⟨off (by decide +kernel) (by decide +kernel) (by decide +kernel) hq, fun h ↦
    off (by decide +kernel) (by decide +kernel) (by decide +kernel) hq (atom_iff.mp h)⟩
  atom q hq h := off (by decide +kernel) (by decide +kernel) (by decide +kernel) hq (atom_iff.mp h)
  got q hq := got_apart (M_nat hq).1
  slot q hq h := by
    have h1 := (ro_nat hq).1
    have hl : "__tls_get_addr" ∈ runtimeSyms := by decide
    have h2 := host_got _ hl
    have h3 := (got_idx _ hl).1
    unfold TlsSlot at h
    rw [Sym.inRange_iff (by omega)] at h
    omega
  guar d d' h := by
    have hs : ∀ r ∈ shared 0x2000#64 0x2328#64 0x2400#64, ∀ i < r.2,
        d'.get? (r.1 + BitVec.ofNat 64 i) = d.get? (r.1 + BitVec.ofNat 64 i) := fun r hr i hi ↦
      h _ ⟨r, hr, inRange_at (shares.wrap hr).1 hi⟩
    exact ⟨hs (0x2000#64, 8) (by simp [shared]),
      fun _ hw ↦ .inl (hw.of_agree (hs (0x2000#64 + 256#64, 8) (by simp [shared]))),
      fun _ hw ↦ .inl (hw.of_agree (hs (0x2000#64 + 384#64, 8) (by simp [shared]))),
      hs (addrOf dtorsKeyLabel, 8) (by simp [shared])⟩
  dtors i hi := by
    refine ⟨(addrOf dtorsKeyLabel, 8), by simp [shared], inRange_at ?_ hi⟩
    rw [host_key]
    unfold NoWrap
    decide

theorem stack : Stk M e0 (128 + 128) where
  le := by decide
  top := by decide
  align := by decide
  own q hq := by
    obtain ⟨r, hr, h⟩ := stk_of hq
    exact ⟨r, List.mem_append_right _ hr, h⟩

theorem ranges : Ranges H M e0 (128 + 128) (ws 0x1000#64) (rs 0x2000#64 0x2400#64) := by
  have hw : ∀ r ∈ cellL ++ roL, NoWrap r.1 r.2 ∧ 0 < r.2 := by
    unfold NoWrap
    decide +kernel
  rw [ws_eq, show rs 0x2000#64 0x2400#64 = roL from rfl]
  refine ⟨fun r hr i hi ↦ ⟨r, List.mem_append_left _ hr, inRange_at (hw r (List.mem_append_left _ hr)).1 hi⟩,
    fun r hr i hi h ↦ off (A := cellL) (B := stkL) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      ⟨r, hr, inRange_at (hw r (List.mem_append_left _ hr)).1 hi⟩ (stk_of h), ?_,
    fun r hr i hi ↦ ⟨r, hr, inRange_at (hw r (List.mem_append_right _ hr)).1 hi⟩, hw⟩
  unfold Apart
  decide +kernel

theorem ctx {k : Nat} (hk : NativeRustcX64.Placed code k) :
    Ctx rt Pk H (Others rt Pk H) M M mem e0 0x1000#64 0x2000#64 0x2328#64 0x2400#64 1#64 0x2300#64 2 k 128 where
  set := setting
  sh := shares
  code := hk
  stk := stack
  rng := ranges
  arrW := word (a := 0x2000#64 + 576#64) (by decide) (by decide) (by decide +kernel)
  lenW := word (a := 0x2000#64 + 576#64 + BitVec.ofNat 64 8) (by decide) (by decide) (by decide +kernel)
  small := by decide
  idx := by decide
  lib := Nat.zero_le _
  parked := by decide

theorem mem_ok {q : BitVec 64} (h : 0x168 ≤ q.toNat ∧ q.toNat < 0x4000) : (mem.get? q).isSome ∧ ¬ σ.own q :=
  ⟨by rw [mem_get h.2]; rfl, fun ho ↦ by change 0x10000 ≤ q.toNat at ho; omega⟩

theorem at_loop (k : Nat) :
    LoopAt rt Pk H (Others rt Pk H) M σ mem M e0 0x1000#64 0x2000#64 0x2400#64 1#64 0x2300#64 2 k 51
      (start k) where
  pc := rfl
  join h := absurd h (by decide)
  ok :=
    { sub := fun _ h ↦ h
      mine := fun _ ↦ Iff.rfl
      rt := rtAt
      mem := fun q hq ↦ mem_ok (by
        rcases hq with hq | hq | hq
        · exact M_nat hq
        · exact ro_nat hq
        · exact atom_nat (atom_iff.mp hq))
      ro := fun _ _ ↦ rfl
      know := ⟨Nat.le_refl _, word (a := 0x2400#64) (v := 3) (by decide) (by decide) (by decide +kernel),
        fun q hq ↦ (mem_ok (atom_nat (atom_iff.mp hq))).1⟩
      df := rfl
      solo := fun _ ↦ ⟨rfl, Since.refl⟩
      held := fun _ hb ↦ nomatch hb
      keys := fun _ h ↦ h.elim
      wrote := fun _ h ↦ h.elim }
  body := by
    have hcur : (0x1000#64 : BitVec 64) + addrOf currentDtpoffLabel = 0x1910#64 := by rw [host_cur]; decide
    have z : ∀ x : BitVec 64, x + BitVec.ofInt 64 0 = x := fun x ↦ BitVec.add_zero x
    refine ⟨?_, fun p hp ↦ ?_, fun w hw ↦ ?_⟩
    · show (0x3490#64 : BitVec 64) = frameOf e0 128 + BitVec.ofNat 64 8
      rw [frame_eq]
      decide
    · simp only [kept, cutRegs, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show (0x2000#64 : BitVec 64) = 0x2000#64 + 576#64 + BitVec.ofInt 64 (-576)
        decide
      · rfl
      · rfl
      · show (0x34B0#64 : BitVec 64) = frameOf e0 128 + BitVec.ofInt 64 40
        rw [frame_eq]
        decide
    · simp only [cutWords, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with (rfl | rfl | rfl | rfl) | hw
      · show WordAt mem (frameOf e0 128 + BitVec.ofNat 64 16) 8 (1#64).toNat
        rw [frame_eq]
        exact word (by decide) (by decide) (by decide +kernel)
      · show WordAt mem (frameOf e0 128 + BitVec.ofNat 64 24) 8
          (0x1000#64 + addrOf currentDtpoffLabel + BitVec.ofInt 64 0).toNat
        rw [frame_eq, z, hcur]
        exact word (by decide) (by decide) (by decide +kernel)
      · show WordAt mem (frameOf e0 128 + BitVec.ofNat 64 64) 8 (1#64 * 3#64).toNat
        rw [frame_eq]
        exact word (by decide) (by decide) (by decide +kernel)
      · show WordAt mem (0x1000#64 + addrOf currentDtpoffLabel + BitVec.ofNat 64 0) 8
          (0x2400#64 + 16#64 + BitVec.ofInt 64 0).toNat
        rw [hcur, z]
        exact word (by decide) (by decide) (by decide +kernel)
      · rw [ite_eq_right (by decide)] at hw
        exact absurd hw List.not_mem_nil

/-- **All premises of the wait loop hold together**, at its first cut, on a host with the pinned `worker_main`. -/
theorem loop_ready : ∃ k, Ctx rt Pk H (Others rt Pk H) M M mem e0 0x1000#64 0x2000#64 0x2328#64 0x2400#64 1#64 0x2300#64
      2 k 128 ∧
    LoopAt rt Pk H (Others rt Pk H) M σ mem M e0 0x1000#64 0x2000#64 0x2400#64 1#64 0x2300#64 2 k 51 (start k) :=
  host_main.imp fun k hk ↦ ⟨ctx hk, at_loop k⟩

/-- **The loop goes on from there**: to a cut or to the call of `drain`, and from every such call back to the loop, the
stub in `drain`'s place. -/
theorem loop_goes : ∃ k, Turn rt Pk 0x1000#64 H (Others rt Pk H) Any
      (Next rt Pk H (Others rt Pk H) M σ mem M e0 0x1000#64 0x2000#64 0x2400#64 1#64 0x2300#64 2 k) (start k) ∧
    ∀ c, DrainAt rt Pk H (Others rt Pk H) M σ mem M e0 0x1000#64 0x2000#64 0x2400#64 1#64 0x2300#64 2 k c →
      Runs rt Pk 0x1000#64 H (Others rt Pk H) Any
        (LoopAt rt Pk H (Others rt Pk H) M σ mem M e0 0x1000#64 0x2000#64 0x2400#64 1#64 0x2300#64 2 k 205) c := by
  obtain ⟨k, hC, h⟩ := loop_ready
  obtain ⟨ks, hs⟩ := host_stub
  exact ⟨k, loop_turn hC (by decide) h, fun _ hd ↦ stub_back hC hs hd⟩

end

end ProverAsm.Runtime.Worker.Loop.Witness
