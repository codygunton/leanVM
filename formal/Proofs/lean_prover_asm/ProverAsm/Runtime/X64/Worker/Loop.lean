module

public import ProverAsm.Runtime.X64.Worker.LoopWalks
public meta import ProverAsm.Runtime.X64.Worker.LoopWalks
public import ProverAsm.Runtime.X64.Worker.Main
public import ProverAsm.Runtime.X64.Worker.Know
import all Kraken.X64.Semantics

/-!
# The wait loop of a pool worker

`LoopAt i c`: the worker is at the cut `i` of its loop, with the registers and the words that the loop keeps.
`LoopShares`: what the loop asks of the words that it shares with the dispatcher, and what it does to them (`LoopGuar`).

- `walk_to`: the code between two cuts, from the executor's leaves by one Boolean on each (`edge`);
- `atom_at`: the atomic access at a cut;
- `loop_turn`: FROM EACH CUT ANOTHER CUT IS REACHED, or the call of `drain`, or a stop entry, whatever the shared words
  hold. No other call is made but `syscall` and `__errno_location`: `init_current`'s copy in the loop, with its call of
  `LazyKey::lazy_init` (233937), is not reached, because `CURRENT` is the worker's `Thread`;
- `drain_back`: from `drain`'s return the loop goes on.

These are statements of safety. Nothing says that a sleeping worker wakes, or that the loop ends.
-/

namespace ProverAsm.Runtime.Worker.Loop

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff)
open ProverX64V3Clmul.Pool.Closure0Closure1Closure12 (code jumpTargets)

@[expose] public section

/-- The loop's own ranges: `WORKER_ID`, `IN_TASK`, `CURRENT`. -/
def ws [Kraken.Labels] (tb : BitVec 64) : List (BitVec 64 × Nat) :=
  [(tb + addrOf workerIdDtpoffLabel, 8), (tb + addrOf inTaskDtpoffLabel, 1), (tb + addrOf currentDtpoffLabel, 8)]

/-- Its read-only ranges: the array's address and length, the `Thread`'s id and name. -/
def rs (pool t : BitVec 64) : List (BitVec 64 × Nat) := [(pool + 576#64, 16), (t + 16#64, 24)]

/-- The ghosts: the worker's number, three times it, the array's address and length. -/
def gh (num arr : BitVec 64) (nT : Nat) : Nat → BitVec 64
  | 0 => num
  | 1 => num * 3#64
  | 2 => arr
  | _ => BitVec.ofNat 64 nT

/-- The words that the loop shares: the generation, `parked` at `pk`, the count of the `Thread`, its parker, the word
`entry` by which a worker joins a dispatch, and `exited`; and std's `DTORS`, which the loop does not touch while other
workers may still start. -/
def shared [Kraken.Labels] (pool pk t : BitVec 64) : List (BitVec 64 × Nat) :=
  [(pool, 8), (pk, 1), (t, 8), (t + 40#64, 4), (pool + 256#64, 8), (pool + 384#64, 8),
    (addrOf dtorsKeyLabel, 8)]

/-- **What one segment of the loop does to the shared words**: it never writes the generation nor `DTORS`; `entry` it
leaves, or raises by one from a value whose top bit is clear (open); `exited` it leaves, or raises by one. -/
def LoopGuar [Kraken.Labels] (pool : BitVec 64) (d d' : DataMem) : Prop :=
  (∀ i < 8, d'.get? (pool + BitVec.ofNat 64 i) = d.get? (pool + BitVec.ofNat 64 i)) ∧
    (∀ v : BitVec 64, WordAt d (pool + 256#64) 8 v.toNat → WordAt d' (pool + 256#64) 8 v.toNat ∨
      (v.msb = false ∧ WordAt d' (pool + 256#64) 8 (v + 1#64).toNat)) ∧
    (∀ v : BitVec 64, WordAt d (pool + 384#64) 8 v.toNat → WordAt d' (pool + 384#64) 8 v.toNat ∨
      WordAt d' (pool + 384#64) 8 (v + 1#64).toNat) ∧
    ∀ i < 8, d'.get? (addrOf dtorsKeyLabel + BitVec.ofNat 64 i) = d.get? (addrOf dtorsKeyLabel + BitVec.ofNat 64 i)

/-- **What the loop asks of the hand**: these words are shared, each aligned, apart from the others and off the
runtime's GOT slots; the others keep every shared word mapped, and only drop references to the `Thread`. -/
structure LoopShares [Kraken.Labels] (H : Hand Nat) (pool pk t : BitVec 64) : Prop where
  atom : ∀ r ∈ shared pool pk t, ∀ q, InRange r.1 r.2 q → H.atom q
  got : ∀ r ∈ shared pool pk t, ∀ q, InRange r.1 r.2 q → GotApart q 1
  apart : (shared pool pk t).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2
  align : pool.toNat % 8 = 0 ∧ t.toNat % 8 = 0 ∧ (addrOf dtorsKeyLabel).toNat % 8 = 0
  top : pool.toNat + 592 ≤ 2 ^ 64 ∧ t.toNat + 48 ≤ 2 ^ 64 ∧ t ≠ 0#64
  rely : ∀ x d x' d', H.rely x d x' d' → x' ≤ x ∧ (∀ r, WordAt d t 8 (x + r) → WordAt d' t 8 (x' + r)) ∧
    ((∀ q, H.atom q → (d.get? q).isSome) → ∀ q, H.atom q → (d'.get? q).isSome)
  guar : ∀ d d', LoopGuar pool d d' → H.guar d d'

/-- What the worker knows of the shared words: they are mapped; it holds `r` references to its `Thread`. -/
structure LoopKnow (H : Hand Nat) (t : BitVec 64) (r : Nat) (x : Nat) (d : DataMem) : Prop where
  le : x ≤ 1
  count : WordAt d t 8 (x + r)
  mapped : ∀ q, H.atom q → (d.get? q).isSome

/-- The references that it holds at a cut: one more while it sleeps. -/
def refs (i : Nat) : Nat := if i = 86 ∨ i = 89 ∨ i = 154 ∨ i = 160 ∨ i = 174 then 3 else 2

/-- The address of a word of the worker's own memory. -/
def wAddr [Kraken.Labels] (m0 : MachineData) (tb : BitVec 64) (w : Write) : BitVec 64 :=
  (if w.r = 0 then frameOf m0 128 else tb + addrOf currentDtpoffLabel) + BitVec.ofNat 64 w.off

/-- The environment of the walks from the memory of `m`. -/
abbrev lenv [Kraken.Labels] (m0 : MachineData) (tb pool t num arr : BitVec 64) (nT : Nat) (ret : BitVec 64)
    (m : MachineData) : Env := bodyEnv m0 128 (ws tb) (rs pool t) (gh num arr nT) ret m

/-- **The registers and the words of the cut `i`**, RSP at the frame's offset `o`. -/
structure Body [Kraken.Labels] (m0 : MachineData) (tb pool t num arr : BitVec 64) (nT i : Nat) (m : MachineData)
    (o : Nat := 8) : Prop where
  rsp : rspOf m = frameOf m0 128 + BitVec.ofNat 64 o
  regs : ∀ p ∈ kept ++ cutRegs i, m.regs.get64 p.1 = p.2.eval (lenv m0 tb pool t num arr nT 0 m)
  words : ∀ w ∈ cutWords i, WordAt m.dmem (wAddr m0 tb w) w.n (w.v.eval (lenv m0 tb pool t num arr nT 0 m)).toNat

/-- **The worker at the cut `i`**, its body entered at `m0` (`k` the code's place). -/
structure LoopAt [Host] (rt : Runtime) (Pk : PthreadKeys) (H : Hand Nat) (I : OneThread Nat → OneThread Nat → Prop)
    (M0 : BitVec 64 → Prop) (σ1 : RtState) (d1 : DataMem) (M : BitVec 64 → Prop) (m0 : MachineData)
    (tb pool t num arr : BitVec 64) (nT k i : Nat) (c : OneThread Nat) : Prop where
  ok : Ok rt Pk H I M0 σ1 d1 M (LoopKnow H t (refs i)) c
  pc : c.st.pc = Host.addrOf (k + i)
  body : Body m0 tb pool t num arr nT i c.st.data
  join : i = 201 → reg c.st.data .rcx = reg c.st.data .rax + 1#64 ∧ (reg c.st.data .rax).msb = false

/-- **The worker at its call of `drain`**, the pool in RDI; the call returns to the directive `205`. -/
structure DrainAt [Host] (rt : Runtime) (Pk : PthreadKeys) (H : Hand Nat) (I : OneThread Nat → OneThread Nat → Prop)
    (M0 : BitVec 64 → Prop) (σ1 : RtState) (d1 : DataMem) (M : BitVec 64 → Prop) (m0 : MachineData)
    (tb pool t num arr : BitVec 64) (nT k : Nat) (c : OneThread Nat) : Prop where
  ok : Ok rt Pk H I M0 σ1 d1 M (LoopKnow H t 2) c
  pc : c.st.pc = Kraken.label! "_RNvCsbEINLP2WzYj_8parallel5drain"
  ret : retOf c.st.data = Host.addrOf (k + 205)
  rdi : reg c.st.data .rdi = pool
  body : Body m0 tb pool t num arr nT 205 c.st.data 0

/-- The atomic access at the cut `i` leaves the registers of the cut: from the state `S0` of one word to `S'`. -/
def holds (S0 S' : SState) (i : Nat) : Bool :=
  (Reg64.rsp :: (kept ++ cutRegs i).map (·.1)).all fun r ↦ (S0.reg r).isSome && S'.reg r == S0.reg r

end

public section

/-! ## Values and cuts -/

theorem allOf_of {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ x ∈ l, P x) → AllOf P l
  | [], _ => trivial
  | _ :: _, h => ⟨h _ (List.mem_cons_self ..), allOf_of fun x hx ↦ h x (List.mem_cons_of_mem _ hx)⟩

section
variable [Kraken.Labels] {m0 m m' : MachineData} {tb pool t num arr ret ret' : BitVec 64} {nT i j : Nat}

theorem const_eval {v : Sym} (h : isConst v = true) :
    v.eval (lenv m0 tb pool t num arr nT ret m) = v.eval (lenv m0 tb pool t num arr nT ret' m') := by
  cases v <;> first | rfl | cases h

omit [Kraken.Labels] in
theorem kept_const : ((List.range 256).all fun i ↦ (kept ++ cutRegs i).all fun p ↦ isConst p.2) = true := by
  decide +kernel

omit [Kraken.Labels] in
theorem regs_const {p : Reg64 × Sym} (hp : p ∈ kept ++ cutRegs i) : isConst p.2 = true := by
  by_cases hi : i < 256
  · exact List.all_eq_true.mp (List.all_eq_true.mp kept_const i (List.mem_range.mpr hi)) p hp
  · have h0 : cutRegs i = cutRegs 0 := by
      unfold cutRegs
      split <;> first | omega | rfl
    rw [h0] at hp
    exact List.all_eq_true.mp (List.all_eq_true.mp kept_const 0 (by simp)) p hp

omit [Kraken.Labels] in
theorem words_mem {w : Write} (h : w ∈ cutWords i) :
    isConst w.v = true ∧ w.n = 8 ∧ ((w.r = 0 ∧ 16 ≤ w.off ∧ w.off + 8 ≤ 72) ∨ (w.r = 3 ∧ w.off = 0)) := by
  unfold cutWords at h
  split at h <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  · rcases h with (rfl | rfl | rfl | rfl) | rfl <;> simp [isConst]
  · rcases h with rfl | rfl | rfl | rfl <;> simp [isConst]

/-- The region of a word. -/
theorem word_region {w : Write} (h : w ∈ cutWords i) : ∃ b sz,
    (lenv m0 tb pool t num arr nT ret m).regions[w.r]? = some (b, sz) ∧ w.off + w.n ≤ sz ∧
      wAddr m0 tb w = b + BitVec.ofNat 64 w.off ∧ (lenv m0 tb pool t num arr nT ret m).base w.r = b ∧
      ((b, sz) = (frameOf m0 128, 136) ∨ (b, sz) = (tb + addrOf currentDtpoffLabel, 8)) := by
  obtain ⟨-, h2, h3⟩ := words_mem h
  rcases h3 with ⟨h3, -, h5⟩ | ⟨h3, h4⟩
  · exact ⟨_, _, by rw [h3]; rfl, by rw [h2]; omega, by rw [wAddr, ite_eq_left h3], by rw [h3]; rfl, .inl rfl⟩
  · exact ⟨_, _, by rw [h3]; rfl, by rw [h2, h4], by rw [wAddr, ite_eq_right (by rw [h3]; decide)], by rw [h3]; rfl,
      .inr rfl⟩

end

theorem add_off {x a b a' b' : BitVec 64} (h : a + b = a' + b') : x + a + b = x + a' + b' := by
  rw [BitVec.add_assoc, h, BitVec.add_assoc]

/-! ## The shared words -/

section
variable [Kraken.Labels] {H : Hand Nat} {pool pk t : BitVec 64} {r : Nat}

theorem LoopShares.stable (hS : LoopShares H pool pk t) : Stable H Any (LoopKnow H t r) where
  seen _ _ _ := trivial
  rely x d x' d' h hr := by
    obtain ⟨h1, h2, h3⟩ := hS.rely _ _ _ _ hr
    exact ⟨Nat.le_trans h1 h.le, h2 r h.count, h3 h.mapped⟩
  own x d d' h he := by
    refine ⟨h.le, h.count.of_agree fun i hi ↦ he _ (hS.atom (t, 8) (by simp [shared]) _
      (inRange_at (noWrap_aligned hS.align.2.1) hi)), fun q hq ↦ by rw [he q hq]; exact h.mapped q hq⟩
  mapped x d q h hq := h.mapped q hq

/-- The shared words do not wrap around. -/
theorem LoopShares.wrap (hS : LoopShares H pool pk t) {a : BitVec 64 × Nat} (ha : a ∈ shared pool pk t) :
    NoWrap a.1 a.2 ∧ 0 < a.2 ∧ a.2 ≤ 8 := by
  have h1 := hS.top
  have h2 := hS.align.2.2
  have hk := pk.isLt
  have hd := (addrOf dtorsKeyLabel).isLt
  have ha40 : (t + 40#64).toNat = t.toNat + 40 := toNat_add_of_lt (i := 40) (by omega)
  have h256 : (pool + 256#64).toNat = pool.toNat + 256 := toNat_add_of_lt (i := 256) (by omega)
  have h384 : (pool + 384#64).toNat = pool.toNat + 384 := toNat_add_of_lt (i := 384) (by omega)
  simp only [shared, List.mem_cons, List.not_mem_nil, or_false] at ha
  unfold NoWrap
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩ <;> simp only <;> omega

theorem LoopShares.aligned (hS : LoopShares H pool pk t) {a : BitVec 64 × Nat} (ha : a ∈ shared pool pk t) :
    AlignedWords [a] := by
  have h1 := hS.top
  have h2 := hS.align
  have ha40 : (t + 40#64).toNat = t.toNat + 40 := toNat_add_of_lt (i := 40) (by omega)
  have h256 : (pool + 256#64).toNat = pool.toNat + 256 := toNat_add_of_lt (i := 256) (by omega)
  have h384 : (pool + 384#64).toNat = pool.toNat + 384 := toNat_add_of_lt (i := 384) (by omega)
  intro b hb
  obtain rfl := List.mem_singleton.mp hb
  simp only [shared, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by simp, ?_⟩ <;> simp only <;> omega

/-- Two different shared words are apart. -/
theorem LoopShares.off (hS : LoopShares H pool pk t) {a b : BitVec 64 × Nat} (ha : a ∈ shared pool pk t)
    (hb : b ∈ shared pool pk t) (hne : a ≠ b) {j : Nat} (hj : j < b.2) :
    ¬ InRange a.1 a.2 (b.1 + BitVec.ofNat 64 j) := by
  refine not_inRange_of_apart (hS.wrap hb).1 (hS.wrap ha).1 ?_ (inRange_at (hS.wrap hb).1 hj)
  obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨y, hy, rfl⟩ := List.getElem_of_mem hb
  have hd := List.pairwise_iff_getElem.mp hS.apart
  rcases Nat.lt_trichotomy x y with h | h | h
  · exact Or.symm (hd x y hx hy h)
  · subst h
    exact absurd rfl hne
  · exact hd y x hy hx h

/-- **One shared word changed**, not the count. -/
theorem LoopShares.know_put (hS : LoopShares H pool pk t) {a : BitVec 64 × Nat} (ha : a ∈ shared pool pk t)
    (hne : a ≠ (t, 8)) {x : Nat} {d d' : DataMem} (h : LoopKnow H t r x d) (hso : SameOutside d d' (InRange a.1 a.2))
    (hk : Kept d d') : LoopKnow H t r x d' :=
  ⟨h.le, h.count.of_agree fun _ hj ↦ hso _ (hS.off ha (b := (t, 8)) (by simp [shared]) hne hj),
    fun q hq ↦ hk q (h.mapped q hq)⟩

/-- **The guarantee**, from what the segment did to the pool's words. -/
theorem LoopShares.guar_put (hS : LoopShares H pool pk t) {a : BitVec 64 × Nat} (ha : a ∈ shared pool pk t)
    {d d' : DataMem} (hso : SameOutside d d' (InRange a.1 a.2))
    (h0 : a = (pool, 8) → ∀ q, d'.get? q = d.get? q)
    (h1 : a = (pool + 256#64, 8) → ∀ v : BitVec 64, WordAt d (pool + 256#64) 8 v.toNat →
      WordAt d' (pool + 256#64) 8 v.toNat ∨ (v.msb = false ∧ WordAt d' (pool + 256#64) 8 (v + 1#64).toNat))
    (h2 : a = (pool + 384#64, 8) → ∀ v : BitVec 64, WordAt d (pool + 384#64) 8 v.toNat →
      WordAt d' (pool + 384#64) 8 v.toNat ∨ WordAt d' (pool + 384#64) 8 (v + 1#64).toNat)
    (h3 : a = (addrOf dtorsKeyLabel, 8) → ∀ q, d'.get? q = d.get? q) : H.guar d d' := by
  have m0 : (pool, 8) ∈ shared pool pk t := by simp [shared]
  have m1 : (pool + 256#64, 8) ∈ shared pool pk t := by simp [shared]
  have m2 : (pool + 384#64, 8) ∈ shared pool pk t := by simp [shared]
  have m3 : (addrOf dtorsKeyLabel, 8) ∈ shared pool pk t := by simp [shared]
  refine hS.guar _ _ ⟨fun j hj ↦ ?_, fun v hw ↦ ?_, fun v hw ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases h : a = (pool, 8)
    · exact h0 h _
    · exact hso _ (hS.off ha m0 h hj)
  · by_cases h : a = (pool + 256#64, 8)
    · exact h1 h v hw
    · exact .inl (hw.of_agree fun j hj ↦ hso _ (hS.off ha m1 h hj))
  · by_cases h : a = (pool + 384#64, 8)
    · exact h2 h v hw
    · exact .inl (hw.of_agree fun j hj ↦ hso _ (hS.off ha m2 h hj))
  · by_cases h : a = (addrOf dtorsKeyLabel, 8)
    · exact h3 h _
    · exact hso _ (hS.off ha m3 h hj)

end

section
variable [Host] {rt : Runtime} {Pk : PthreadKeys} {H : Hand Nat} {I : OneThread Nat → OneThread Nat → Prop}
  {M0 M : BitVec 64 → Prop} {σ1 : RtState} {d1 : DataMem} {c c' : OneThread Nat} {m0 : MachineData}
  {B k i nT : Nat} {tb pool pk t num arr : BitVec 64} {Post : OneThread Nat → Prop}

/-- A cut's facts, the registers and the worker's own bytes unchanged. -/
theorem Body.next (hk : Stk M m0 (128 + B)) (hR : Ranges H M m0 (128 + B) (ws tb) (rs pool t)) {m m' : MachineData}
    {o : Nat} (h : Body m0 tb pool t num arr nT i m o)
    (hr : ∀ r ∈ Reg64.rsp :: (kept ++ cutRegs i).map (·.1), m'.regs.get64 r = m.regs.get64 r)
    (hm : ∀ q, M q → m'.dmem.get? q = m.dmem.get? q) : Body m0 tb pool t num arr nT i m' o := by
  refine ⟨(hr _ (List.mem_cons_self ..)).trans h.rsp, fun p hp ↦ (hr p.1 (List.mem_cons_of_mem _
    (List.mem_map_of_mem hp))).trans ((h.regs p hp).trans (const_eval (regs_const hp))), fun w hw ↦ ?_⟩
  obtain ⟨b, sz, -, hle, ha, -, hb⟩ := word_region (m0 := m0) (tb := tb) (pool := pool) (t := t) (num := num)
    (arr := arr) (nT := nT) (ret := 0) (m := m) hw
  rw [const_eval (m' := m) (ret' := 0) (words_mem hw).1]
  refine (h.words w hw).of_agree fun j hj ↦ hm _ ?_
  rw [ha, addr_add]
  rcases hb with hb | hb <;> cases hb
  · exact frame_own hk (by omega)
  · exact hR.own (tb + addrOf currentDtpoffLabel, 8) (by simp [ws]) _ (show w.off + j < 8 by omega)

/-- **The machine meets the walk's state.** -/
theorem st_match {r : Nat} (h : Ok rt Pk H I M0 σ1 d1 M (LoopKnow H t r) c)
    (hb : Body m0 tb pool t num arr nT i c.st.data)
    (hR : Ranges H M m0 (128 + B) (ws tb) (rs pool t)) (harr : WordAt d1 (pool + 576#64) 8 arr.toNat)
    (hlen : WordAt d1 (pool + 576#64 + BitVec.ofNat 64 8) 8 nT) (hnT : nT < 2 ^ 64) {ret : BitVec 64} :
    Match (lenv m0 tb pool t num arr nT ret c.st.data) (st i) c.st.data := by
  have ro : ∀ o v, o + 8 ≤ 16 → WordAt d1 (pool + 576#64 + BitVec.ofNat 64 o) 8 v →
      WordAt c.st.data.dmem (pool + 576#64 + BitVec.ofNat 64 o) 8 v := fun o v ho hw ↦ hw.of_agree fun j hj ↦
    h.ro _ (by rw [addr_add]; exact hR.ro (pool + 576#64, 16) (by simp [rs]) (o + j) (show o + j < 16 by omega))
  refine body_match rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
    ⟨hb.rsp, allOf_of fun p hp ↦ (hb.regs p hp).trans (const_eval (regs_const hp))⟩ trivial trivial
    (allOf_of fun w hw ↦ ?_) trivial
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨b, sz, -, -, ha, hbs, -⟩ := word_region (m0 := m0) (tb := tb) (pool := pool) (t := t) (num := num)
      (arr := arr) (nT := nT) (ret := ret) (m := c.st.data) hw
    rw [hbs, ← ha, const_eval (m' := c.st.data) (ret' := 0) (words_mem hw).1]
    exact hb.words w hw
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ro 0 _ (by decide) (at0 harr)
    · have := ro 8 _ (by decide) hlen
      show WordAt _ _ 8 (BitVec.ofNat 64 nT).toNat
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnT]

/-- **A leaf that meets the cut `j`.** -/
theorem edge_body (hk : Stk M m0 (128 + B)) (hR : Ranges H M m0 (128 + B) (ws tb) (rs pool t))
    (hb : Body m0 tb pool t num arr nT i c.st.data) {ret : BitVec 64} {S : SState} {s : MachineState}
    (hwf : (lenv m0 tb pool t num arr nT ret c.st.data).WFRo)
    (hm : Match (lenv m0 tb pool t num arr nT ret c.st.data) S s.data) (ha : After M s c')
    (hv : Moved M (lenv m0 tb pool t num arr nT ret c.st.data) S c c') (hO : writesOk S = true) {j : Nat}
    {o : Nat} (he : edge (cutWords i) S j o = true) : Body m0 tb pool t num arr nT j c'.st.data o := by
  simp only [edge, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true, List.contains_iff_mem] at he
  refine ⟨(ha.reg hm he.1.1).trans ?_, fun p hp ↦ (ha.reg hm (he.1.2 p hp).1).trans (const_eval (regs_const hp)),
    fun w hw ↦ ?_⟩
  · show frameOf m0 128 + BitVec.ofInt 64 (o : Int) = _
    rw [BitVec.ofInt_natCast]
  obtain ⟨b, sz, hbr, hle, hadr, -, hbb⟩ := word_region (m0 := m0) (tb := tb) (pool := pool) (t := t) (num := num)
    (arr := arr) (nT := nT) (ret := ret) (m := c.st.data) hw
  obtain ⟨hc, hn, -⟩ := words_mem hw
  have hM : ∀ j < w.n, M (b + BitVec.ofNat 64 (w.off + j)) := fun j hj ↦ by
    rcases hbb with h' | h' <;> cases h'
    · exact frame_own hk (by omega)
    · exact hR.own (tb + addrOf currentDtpoffLabel, 8) (by simp [ws]) _ (show w.off + j < 8 by omega)
  rw [hadr]
  rcases (he.2 w hw).2 with h1 | ⟨h1, h2⟩
  · have := written hm ha hbr hle (v := w.v) (fun x hx ↦ h1 x (List.mem_range.mpr hx))
      (by rw [hn]; exact Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)) hM
    rwa [const_eval (m' := c'.st.data) (ret' := 0) hc] at this
  · have := hb.words w h1
    rw [hadr, const_eval (m' := c'.st.data) (ret' := 0) hc] at this
    exact hv.word hm hwf hbr hle h2 hO hM this

/-- **The atomic access at a cut**: from the state `S0` of the one word at `a` to one of the states `outs`. The cut's
registers and the worker's bytes stay; `hput` is what the access does to the shared words. -/
theorem atom_at (hs : Setting rt Pk H I M0) (hS : LoopShares H pool pk t) (hk : Stk M m0 (128 + B))
    (hR : Ranges H M m0 (128 + B) (ws tb) (rs pool t)) (h : LoopAt rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k i c)
    {a : BitVec 64 × Nat} (ha : a ∈ shared pool pk t) {vars : Nat → BitVec 64} {S0 : SState}
    {outs : List (SState × Bool)} {cond : Bool → Prop}
    (hm : Match (Env.ofMachine c.st.data [a] vars 0) S0 c.st.data) (hat : AtomicAt Host.exe [a] c.st)
    (hst : step1 Host.exe c.st fun s ↦ (∃ o ∈ outs, Match (Env.ofMachine c.st.data [a] vars 0) o.1 s.data ∧ cond o.2) ∧
      s.pc = Host.addrOf (k + i + 1))
    (hkeep : (outs.all fun o ↦ holds S0 o.1 i) = true) {r : Nat}
    (hput : ∀ o ∈ outs, cond o.2 → ∀ s : MachineState, Match (Env.ofMachine c.st.data [a] vars 0) o.1 s.data →
      SameOutside c.st.data.dmem s.data.dmem (InRange a.1 a.2) → Kept c.st.data.dmem s.data.dmem →
      LoopKnow H t r c.aux s.data.dmem ∧ H.guar c.st.data.dmem s.data.dmem)
    (cont : ∀ o ∈ outs, cond o.2 → ∀ (s : MachineState) (c' : OneThread Nat),
      Match (Env.ofMachine c.st.data [a] vars 0) o.1 s.data →
      Ok rt Pk H I M0 σ1 d1 M (LoopKnow H t r) c' → c'.st.pc = Host.addrOf (k + i + 1) →
      (∀ r', c'.st.data.regs.get64 r' = s.data.regs.get64 r') → c'.st.data.status = s.data.status →
      Body m0 tb pool t num arr nT i c'.st.data → Runs rt Pk tb H I Any Post c') :
    Turn rt Pk tb H I Any Post c := by
  obtain ⟨hnw, h0, h8⟩ := hS.wrap ha
  have hwf : (Env.ofMachine c.st.data [a] vars 0).WFRo :=
    wfRo_split [a] [] rfl rfl (fun x hx ↦ by
      rw [List.append_nil, List.mem_singleton] at hx
      subst hx
      exact ⟨fun j hj ↦ h.ok.know.mapped _ (hS.atom _ ha _ (inRange_at hnw hj)), hnw⟩)
      (List.pairwise_singleton _ _) fun _ _ _ hr ↦ nomatch hr
  have hso : ∀ (S : SState) (s : MachineState), Match (Env.ofMachine c.st.data [a] vars 0) S s.data →
      SameOutside c.st.data.dmem s.data.dmem (InRange a.1 a.2) := fun S s hm' q hq ↦
    hm'.outside q fun r b sz hb' h3 ↦ hq (by
      cases r with
      | zero =>
        cases hb'
        exact (Sym.inRange_iff hnw).mpr h3
      | succ r => cases hb')
  refine h.ok.atomicT hs (K' := LoopKnow H t r) hS.stable (a := a) (hS.aligned ha) hat (hS.atom a ha) (hS.got a ha)
    (Q := fun s ↦ (∃ o ∈ outs, Match (Env.ofMachine c.st.data [a] vars 0) o.1 s.data ∧ cond o.2) ∧
      s.pc = Host.addrOf (k + i + 1))
    (step1_mono hst fun s hs' ↦ ?_) fun s c' ⟨⟨o, ho, hm', hc⟩, hpc⟩ hc' haft _ ↦ ?_
  · obtain ⟨⟨o, ho, hm', hc⟩, hpc⟩ := hs'
    have h1 := hso _ _ hm'
    have h2 := hm'.kept_ro hwf
    exact ⟨⟨⟨o, ho, hm', hc⟩, hpc⟩, h1, h2, (hm'.df.trans hm.df.symm).trans h.ok.df, hput o ho hc s hm' h1 h2⟩
  · have hrg : ∀ r', c'.st.data.regs.get64 r' = s.data.regs.get64 r' := fun r' ↦ by rw [haft.regs]
    refine cont o ho hc s c' hm' hc' (haft.pc.trans hpc) hrg (by rw [haft.st]) (h.body.next hk hR
      (fun p hp ↦ (hrg _).trans ?_) fun q hq ↦ (haft.mem q hq).trans (hso _ _ hm' q fun h' ↦
        (hs.ro q (h.ok.sub q hq)).2 (hS.atom a ha q h')))
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hkeep o ho) p hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h1.1
    exact (hm'.regs p v (h1.2.trans hv)).trans (hm.regs p v hv).symm

/-- **The code after a cut's access**, to the next cuts. `lv` are the walk's leaves from the directive `i'`. -/
theorem walk_to (hs : Setting rt Pk H I M0) (hS : LoopShares H pool pk t) (hp : NativeRustcX64.Placed code k)
    (hk : Stk M m0 (128 + B)) (hR : Ranges H M m0 (128 + B) (ws tb) (rs pool t))
    (harr : WordAt d1 (pool + 576#64) 8 arr.toNat) (hlen : WordAt d1 (pool + 576#64 + BitVec.ofNat 64 8) 8 nT)
    (hnT : nT < 2 ^ 64) {i' j r : Nat} (h : Ok rt Pk H I M0 σ1 d1 M (LoopKnow H t r) c)
    (hpc : c.st.pc = Host.addrOf (k + i')) (hb : Body m0 tb pool t num arr nT i c.st.data) {lv : List Leaf}
    (hw : run code jumpTargets stops i' (st i) = some lv) (hlv : stopsAt j lv = true)
    (cont : ∀ lf ∈ lv, ∀ s c', lf.Holds (lenv m0 tb pool t num arr nT (Host.addrOf (k + j)).toBitVec c.st.data) k s →
      Ok rt Pk H I M0 σ1 d1 M (LoopKnow H t r) c' → After M s c' →
      (∀ x o, edge (cutWords i) lf.S x o = true → Body m0 tb pool t num arr nT x c'.st.data o) →
      Runs rt Pk tb H I Any Post c') :
    Runs rt Pk tb H I Any Post c := by
  refine h.body hs hS.stable hk hR hp (vars := gh num arr nT) hw hlv hpc (st_match h hb hR harr hlen hnT)
    fun lf hlf s hh c' hc' ha hv ↦ cont lf hlf s c' hh hc' ha fun x o hx ↦ ?_
  have hO : writesOk lf.S = true := by
    have := List.all_eq_true.mp hlv lf hlf
    rw [Bool.and_eq_true] at this
    exact this.1
  exact edge_body hk hR hb (body_wf hs h hk hR) hh.1 ha hv hO hx

end

end

end ProverAsm.Runtime.Worker.Loop
