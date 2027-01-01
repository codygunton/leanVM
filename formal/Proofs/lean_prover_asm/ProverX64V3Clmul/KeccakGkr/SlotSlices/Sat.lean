module

public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Dispatch
public import ProverAsm.Witness.PlaceHost
import ProverAsm.Heavy

/-!
# `slot_slices`' premises on the job hold together

`slices_premises_sat`: for every runtime, every committed array and every step point there are a host that has the claim's code, and a memory, in
which `JobIn`, `TaskEnv.Ok` and `TaskEnv.Model` hold with one task: 256 instances, one slot, one worker. The host and the memory are made up. They
show that the premises do not contradict each other, and give no premise of `slices_dispatch` to any caller.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotSlices.Sat

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.Model.KeccakGkr (Shape)
open LeanVM.Prover (eqTable)
open ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceHost ProverAsm.Witness.ImageWindows
open ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1

@[expose] public section

/-! ## The host -/

def symE : Label := match code.head? with
  | some (.label l) => l
  | _ => ""

theorem okE : fnOk symE ".LSlotSlicesClosure0Closure1" 1000003 4096 code = true := by decide +kernel

/-- The claim's code, as a function of the host. -/
def fnE : Fn := ⟨symE, ".LSlotSlicesClosure0Closure1", 1000003, 4096, _, okE⟩

/-- The data labels: the task's literals and masks, the thread-local's index, the runtime's GOT slots. -/
def labelsE : List Label := [".LCPI256_8", ".LCPI256_9", ".LCPI256_10", ".LCPI256_0", ".LCPI256_1", ".LCPI256_2", ".LCPI256_3", ".LCPI256_4",
  ".LCPI256_5", ".LCPI256_6", ".LCPI256_7", ".LCPI256_12", workerIdTlsIndexLabel] ++ runtimeSyms.map gotLabel

theorem bytesE : bytes (joined [fnE]) ≤ ProverAsm.Witness.PlaceHost.dataAt := Nat.le_trans (joined_bytes [fnE]) (by decide)

theorem countE : labelsE.length ≤ 2 ^ 20 := by decide +kernel

theorem ownE : ([fnE].flatMap (·.own)).Nodup := by decide +kernel

theorem apartE : ∀ l ∈ labelsE, ownOf l ∉ [fnE].flatMap (·.own) := by decide +kernel

@[instance_reducible] def hostE : Host := placeHost [fnE] labelsE bytesE countE

/-! ## The memory -/

/-- Objects of bytes: address, length, bytes. -/
def put : List (Nat × Nat × (Nat → UInt8)) → DataMem
  | [] => ∅
  | e :: l => writeBytes (put l) (BitVec.ofNat 64 e.1) e.2.2 e.2.1

/-- The bytes of the words `ws`. -/
def wbs (ws : List Nat) (i : Nat) : UInt8 := UInt8.ofNat (ws.getD (i / 8) 0 / 256 ^ (i % 8))

/-- The objects of words that a claim reads: the job's environment, the task's, the literals, the masks, the thread-local's index. -/
def wordsE : List (Nat × List Nat) :=
  [(0x2000000, [0x2010000, 0x2020000]), (0x2010000, [0x3000000, 1, 1]), (0x2020000, [0, 0x2030000, 0x2060000]), (0x2030000, [0x2040000]),
    (0x2040000, [0x2050000]), (0x2050000, [1]), (0x2060000, [0x2070000]),
    (0x2070000, [0x2080000, 0x2100000, 256, 0x2090000, 0x20a0000, 0x20b0000]), (0x2080000, [1]), (0x2090000, [256]),
    (0x20a0000, [0, 0, 0, 0, 0x2110000, 768, 32]), (0x20b0000, [0, 0x2120000, 1]),
    (0x1000000, [47851476196393130]), (0x1004000, [225176545447116]), (0x1008000, [4042322160]),
    (0x100c000, [9259409632122667136, 9259410735929262208, 1878705283966992512, 1951044352981631104]),
    (0x1010000, [576602041703497856, 648941110718136448, 9259429500641378432, 9259430604447973504]),
    (0x1014000, [9259542123273783296, 9259542123273783553, 9259542121555329152, 9259542121572171904]),
    (0x1018000, [9259542121252159616, 9259542121269002368, 9259542123273787922, 9259542123273788179]),
    (0x101c000, [9259414047349047424, 9259415151155642496, 2168061560025546880, 2240400629040185472]),
    (0x1020000, [865958317762052224, 938297386776690816, 9259433915867758720, 9259435019674353792]),
    (0x1024000, [9259542123273784324, 9259542123273784581, 9259542121622700160, 9259542121639542912]),
    (0x1028000, mask7), (0x102c000, [15]), (0x1030000, [0, 0])]

/-- The ranges that a claim reads. -/
def spansE : List (Nat × Nat) := [(0x2100000, 2048), (0x2110000, 49152), (0x2120000, 24)] ++ wordsE.map fun p ↦ (p.1, 8 * p.2.length)

/-- The bytes that a claim reads. -/
def readE (q : BitVec 64) : Prop := ∃ s ∈ spansE, InRange (BitVec.ofNat 64 s.1) s.2 q

variable (committed : Array K) (point : List E)

/-- The task's environment, with the model's data. -/
def envE : TaskEnv where
  cnt := 1
  n := 256
  cl := 256
  hl := 1
  f40 := 768
  f48 := 32
  qc := 0x2080000#64
  qn := 0x2090000#64
  cp := 0x2100000#64
  fp := 0x20a0000#64
  nib := 0x2110000#64
  hv := 0x20b0000#64
  ha := 0x2120000#64
  cb i := ((committed.getD (i / 8) 0).lane >>> (8 * (i % 8)).toUInt64).toUInt8
  hb i := ProverAsm.Mle.byteOf ((eqTable (point.drop 8)).getD (i / 24) 0) (i % 24)
  nibs := (ProverAsm.Mle.bitFoldNew (eqTable (point.take 8))).nibbles

def objsE : List (Nat × Nat × (Nat → UInt8)) :=
  [(0x3000000, 128, wbs [2 ^ 64 - 1]), (0x2100000, 2048, (envE committed point).cb),
    (0x2110000, 49152, fun i ↦ (envE committed point).nibs (i / 64) (i % 64 / 32) (i % 32)), (0x2120000, 24, (envE committed point).hb)] ++
  wordsE.map fun p ↦ (p.1, 8 * p.2.length, wbs p.2)

/-- The memory at the dispatch's start. -/
def memE : DataMem := put (objsE committed point)

/-- The job's data. -/
def ctxE [Host] (rt : Runtime) (m0 : MachineData) : Ctx where
  rt := rt
  S := 5376 + 8 + rt.budget
  S' := rt.budget
  m0 := m0
  tb := 0
  w := 0
  start := 0
  stop := 0
  T := 1
  slots := 1
  R := readE
  W _ := False
  data := 0x2000000#64
  sv := 0x2010000#64
  cl := 0x2020000#64
  arr := 0x3000000#64
  p1 := 0x2030000#64
  p2 := 0x2040000#64
  p3 := 0x2050000#64
  c2 := 0x2060000#64
  cenv := 0x2070000#64
  stp := AtStop

end

public section

/-- Objects that are apart and end below `2 ^ 64`. -/
@[expose] def Apart (l : List (Nat × Nat)) : Prop := (∀ s ∈ l, s.1 + s.2 ≤ 2 ^ 64) ∧ l.Pairwise fun s s' ↦ s.1 + s.2 ≤ s'.1 ∨ s'.1 + s'.2 ≤ s.1

theorem put_get : ∀ (l : List (Nat × Nat × (Nat → UInt8))), Apart (l.map fun e ↦ (e.1, e.2.1)) → ∀ e ∈ l, ∀ i < e.2.1,
    (put l).get? (BitVec.ofNat 64 e.1 + BitVec.ofNat 64 i) = some (e.2.2 i)
  | [], _, _, h, _, _ => absurd h List.not_mem_nil
  | e0 :: l, ⟨h1, h2⟩, e, he, i, hi => by
    rw [List.map_cons, List.pairwise_cons] at h2
    have b0 : e0.1 + e0.2.1 ≤ 2 ^ 64 := h1 (e0.1, e0.2.1) List.mem_cons_self
    have tn : ∀ a b : Nat, a + i < 2 ^ 64 → b < 2 ^ 64 → (BitVec.ofNat 64 a + BitVec.ofNat 64 i - BitVec.ofNat 64 b).toNat = (a + i + (2 ^ 64 - b)) % 2 ^ 64 :=
      fun a b ha hb ↦ by rw [← BitVec.ofNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.add_comm]
    unfold put
    rw [get?_writeBytes _ _ _ _ _ (by omega)]
    rcases List.mem_cons.1 he with rfl | he
    · rw [tn _ _ (by omega) (by omega), show (e.1 + i + (2 ^ 64 - e.1)) % 2 ^ 64 = i by omega, ite_eq_left hi]
    · have b1 : e.1 + e.2.1 ≤ 2 ^ 64 := h1 (e.1, e.2.1) (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun e : Nat × Nat × (Nat → UInt8) ↦ (e.1, e.2.1)) he))
      have ap : e0.1 + e0.2.1 ≤ e.1 ∨ e.1 + e.2.1 ≤ e0.1 := h2.1 (e.1, e.2.1) (List.mem_map_of_mem (f := fun e : Nat × Nat × (Nat → UInt8) ↦ (e.1, e.2.1)) he)
      by_cases hz : e0.2.1 = 0
      · rw [hz, ite_eq_right (Nat.not_lt_zero _)]
        exact put_get l ⟨fun s hs ↦ h1 s (List.mem_cons_of_mem _ hs), h2.2⟩ e he i hi
      · rw [tn _ _ (by omega) (by omega), ite_eq_right (by omega)]
        exact put_get l ⟨fun s hs ↦ h1 s (List.mem_cons_of_mem _ hs), h2.2⟩ e he i hi

theorem apart_spans : Apart ((0x3000000, 128) :: spansE) := by unfold Apart; decide +kernel

variable (committed : Array K) (point : List E)

theorem spans_eq : (objsE committed point).map (fun e ↦ (e.1, e.2.1)) = (0x3000000, 128) :: spansE := rfl

theorem mem_get {e : Nat × Nat × (Nat → UInt8)} (he : e ∈ objsE committed point) {i : Nat} (hi : i < e.2.1) :
    (memE committed point).get? (BitVec.ofNat 64 e.1 + BitVec.ofNat 64 i) = some (e.2.2 i) :=
  put_get _ (by rw [spans_eq]; exact apart_spans) e he i hi

/-- A word of an object of words. -/
theorem word_get {a j : Nat} {ws : List Nat} (h : (a, 8 * ws.length, wbs ws) ∈ objsE committed point ∨ (a, ws) ∈ wordsE) (hj : j < ws.length)
    (hw : ws.getD j 0 < 2 ^ 64) : WordAt (memE committed point) (BitVec.ofNat 64 a + BitVec.ofNat 64 (8 * j)) 8 (ws.getD j 0) := by
  have hm : (a, 8 * ws.length, wbs ws) ∈ objsE committed point := h.elim id fun h ↦
    List.mem_append_right _ (List.mem_map_of_mem (f := fun p : Nat × List Nat ↦ (p.1, 8 * p.2.length, wbs p.2)) h)
  refine wordAt_of_digits (by norm_num; exact hw) fun i hi ↦ ?_
  rw [add_off, mem_get committed point hm (i := 8 * j + i) (by show _ < 8 * ws.length; omega)]
  unfold wbs
  dsimp only
  rw [show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega]

/-- A table of words is in memory if each is in `wordsE`. -/
theorem words_ok {l : List (BitVec 64 × Nat × Nat)}
    (h : ∀ t ∈ l, ∃ p ∈ wordsE, ∃ j < p.2.length, t.1 = BitVec.ofNat 64 p.1 ∧ t.2.1 = 8 * j ∧ t.2.2 = p.2.getD j 0 ∧ t.2.2 < 2 ^ 64) :
    ∀ t ∈ l, WordAt (memE committed point) (t.1 + BitVec.ofNat 64 t.2.1) 8 t.2.2 ∧ t.2.2 < 2 ^ 64 := fun t ht ↦ by
  obtain ⟨p, hp, j, hj, e1, e2, e3, e4⟩ := h t ht
  rw [e1, e2]
  refine ⟨?_, e4⟩
  rw [e3]
  exact word_get committed point (.inr hp) hj (e3 ▸ e4)

theorem span_noWrap {s : Nat × Nat} (h : s ∈ (0x3000000, 128) :: spansE) (hp : 0 < s.2) : (BitVec.ofNat 64 s.1).toNat = s.1 ∧ s.1 + s.2 ≤ 2 ^ 64 := by
  have := apart_spans.1 s h
  exact ⟨by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega), this⟩

/-- A table of objects is read if each is in `spansE`. -/
theorem objs_ok {l : List (BitVec 64 × Nat)} (h : ∀ r ∈ l, ∃ s ∈ spansE, r.1 = BitVec.ofNat 64 s.1 ∧ r.2 ≤ s.2 ∧ 0 < s.2) :
    ∀ r ∈ l, NoWrap r.1 r.2 ∧ ∀ i < r.2, readE (r.1 + BitVec.ofNat 64 i) := fun r hr ↦ by
  obtain ⟨s, hs, e1, e2, e3⟩ := h r hr
  obtain ⟨n1, n2⟩ := span_noWrap (List.mem_cons_of_mem _ hs) e3
  refine ⟨?_, fun i hi ↦ ⟨s, hs, ?_⟩⟩
  · unfold NoWrap
    rw [e1, n1]; omega
  · rw [e1]
    exact inRange_ofNat (by omega) (by omega)

theorem read_mapped {q : BitVec 64} (h : readE q) : ((memE committed point).get? q).isSome := by
  obtain ⟨s, hs, hq⟩ := h
  have hm : s ∈ (objsE committed point).map fun e ↦ (e.1, e.2.1) := by rw [spans_eq]; exact List.mem_cons_of_mem _ hs
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
  have := mem_get committed point he (i := (q - BitVec.ofNat 64 e.1).toNat) hq
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  rw [this]; rfl

/-- The worker's slot is off what a claim reads. -/
theorem slot_off {q : BitVec 64} (h : InRange (0x3000000#64) 128 q) : ¬ readE q := fun ⟨s, hs, hq⟩ ↦ by
  have hp : 0 < s.2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
  obtain ⟨n1, n2⟩ := span_noWrap (List.mem_cons_of_mem _ hs) hp
  have h1 := (Sym.inRange_iff (by rw [n1]; exact n2)).1 hq
  have h2 := (Sym.inRange_iff (by decide)).1 h
  rw [n1] at h1
  have h3 : 0x3000000 + 128 ≤ s.1 ∨ s.1 + s.2 ≤ 0x3000000 := (List.pairwise_cons.1 apart_spans.2).1 s hs
  have e : (0x3000000#64).toNat = 0x3000000 := rfl
  omega

theorem env_model : (envE committed point).Model ⟨8, 25⟩ committed point := ⟨rfl, rfl, by decide, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, rfl⟩

section
attribute [local instance] hostE

theorem addrE {l : Label} (h : l ∈ labelsE) : addrOf l = BitVec.ofNat 64 (idxAddr labelsE l) := place_data bytesE countE ownE apartE h

theorem env_ok : (envE committed point).Ok (0x2070000#64) readE (memE committed point) where
  words := words_ok committed point (by
    show ∀ t ∈ ([(0x2070000#64, 0, 0x2080000), (0x2070000#64, 8, 0x2100000), (0x2070000#64, 16, 256), (0x2070000#64, 24, 0x2090000), (0x2070000#64, 32, 0x20a0000),
      (0x2070000#64, 40, 0x20b0000), (0x2080000#64, 0, 1), (0x2090000#64, 0, 256), (0x20a0000#64, 32, 0x2110000), (0x20a0000#64, 40, 768), (0x20a0000#64, 48, 32),
      (0x20b0000#64, 8, 0x2120000), (0x20b0000#64, 16, 1)] : List (BitVec 64 × Nat × Nat)), _
    decide +kernel)
  obj r hr := by
    have h := objs_ok (l := [(0x2070000#64, 48), (0x2080000#64, 8), (0x2090000#64, 8), (0x20a0000#64, 56), (0x20b0000#64, 24), (0x2100000#64, 2048),
      (0x2110000#64, 49152), (0x2120000#64, 24)]) (by decide +kernel) r hr
    exact ⟨fun i hi ↦ read_mapped committed point (h.2 i hi), h⟩
  cbs i hi := mem_get committed point (e := (0x2100000, 2048, _)) (List.mem_cons_of_mem _ List.mem_cons_self) hi
  hbs i hi := mem_get committed point (e := (0x2120000, 24, _)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hi
  nibsA e he u hu i hi := by
    refine (mem_get committed point (e := (0x2110000, 49152, fun i ↦ (envE committed point).nibs (i / 64) (i % 64 / 32) (i % 32)))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (i := 64 * e + 32 * u + i) (by show _ < 49152; omega)).trans ?_
    dsimp only
    rw [show (64 * e + 32 * u + i) / 64 = e by omega, show (64 * e + 32 * u + i) % 64 / 32 = u by omega, show (64 * e + 32 * u + i) % 32 = i by omega]
  masks l hl := by
    have hc : ∀ l ∈ rodMasks, l.1 ∈ labelsE ∧ (idxAddr labelsE l.1, l.2) ∈ wordsE ∧ l.2.length = 4 ∧ (∀ j < 4, l.2.getD j 0 < 2 ^ 64) ∧
        idxAddr labelsE l.1 % 32 = 0 := by decide +kernel
    obtain ⟨h1, h2, h3, h4, h5⟩ := hc l hl
    have hs : (idxAddr labelsE l.1, 32) ∈ spansE := by
      have := List.mem_append_right [(0x2100000, 2048), (0x2110000, 49152), (0x2120000, 24)] (List.mem_map_of_mem (f := fun p : Nat × List Nat ↦ (p.1, 8 * p.2.length)) h2)
      rw [h3] at this
      exact this
    have h := objs_ok (l := [(BitVec.ofNat 64 (idxAddr labelsE l.1), 32)]) (fun r hr ↦ ⟨_, hs, by cases List.mem_singleton.1 hr; exact ⟨rfl, Nat.le_refl _, Nat.succ_pos _⟩⟩) _
      List.mem_cons_self
    rw [addrE h1]
    refine ⟨fun j hj ↦ word_get committed point (.inr h2) (by omega) (h4 j hj), h.1, h.2, ?_⟩
    rw [(span_noWrap (List.mem_cons_of_mem _ hs) (Nat.succ_pos _)).1]
    exact h5
  low4 := by
    have hc : ".LCPI256_12" ∈ labelsE ∧ idxAddr labelsE ".LCPI256_12" = 0x102c000 := by decide +kernel
    rw [addrE hc.1, hc.2]
    have hm : (0x102c000, 8, wbs [15]) ∈ objsE committed point := List.mem_append_right _
      (List.mem_map_of_mem (f := fun p : Nat × List Nat ↦ (p.1, 8 * p.2.length, wbs p.2)) (show (0x102c000, [15]) ∈ wordsE by decide +kernel))
    exact ⟨(mem_get committed point hm (i := 0) (by decide)).trans (by decide), (0x102c000, 8), by decide +kernel, by unfold InRange; decide⟩

theorem job_in (rt : Runtime) (m0 : MachineData) (k : Nat) {job : Job} (hd : job.data = 0x2000000#64) (he : job.entry = Host.addrOf (k + 0)) (ht : job.tasks = 1) :
    JobIn k (ctxE rt m0) (fun _ ↦ 0) True job (fun q ↦ readE q ∨ InRange (0x3000000#64) 128 q) (memE committed point) where
  data := hd
  entry := he
  tasks := by rw [ht]; decide
  ids := trivial
  room := Nat.le_refl _
  budget := Nat.le_refl _
  words p hp := (words_ok committed point (l := [(0x2000000#64, 0, 0x2010000), (0x2000000#64, 8, 0x2020000), (0x2010000#64, 0, 0x3000000), (0x2010000#64, 8, 1),
    (0x2010000#64, 16, 1), (0x2020000#64, 8, 0x2030000), (0x2020000#64, 16, 0x2060000), (0x2030000#64, 0, 0x2040000), (0x2040000#64, 0, 0x2050000),
    (0x2050000#64, 0, 1), (0x2060000#64, 0, 0x2070000)]) (by decide +kernel) p hp).1
  obj := objs_ok (l := [(0x2000000#64, 16), (0x2010000#64, 24), (0x2020000#64, 24), (0x2030000#64, 8), (0x2040000#64, 8), (0x2050000#64, 8), (0x2060000#64, 8)])
    (by decide +kernel)
  idx := by
    have hc : workerIdTlsIndexLabel ∈ labelsE ∧ idxAddr labelsE workerIdTlsIndexLabel = 0x1030000 := by decide +kernel
    rw [addrE hc.1, hc.2]
    refine ⟨by unfold NoWrap; decide, fun q hq ↦ ⟨(0x1030000, 16), by decide +kernel, hq⟩, ?_⟩
    exact word_get committed point (a := 0x1030000) (j := 1) (ws := [0, 0]) (.inr (by decide +kernel)) (by decide) (by decide)
  lit l hl := by
    have hc : ∀ l ∈ lits, l.1 ∈ labelsE ∧ (idxAddr labelsE l.1, [l.2.toNat]) ∈ wordsE := by decide +kernel
    obtain ⟨h1, h2⟩ := hc l hl
    have hs : (idxAddr labelsE l.1, 8) ∈ spansE :=
      List.mem_append_right [(0x2100000, 2048), (0x2110000, 49152), (0x2120000, 24)] (List.mem_map_of_mem (f := fun p : Nat × List Nat ↦ (p.1, 8 * p.2.length)) h2)
    have h := objs_ok (l := [(BitVec.ofNat 64 (idxAddr labelsE l.1), 8)]) (fun r hr ↦ ⟨_, hs, by cases List.mem_singleton.1 hr; exact ⟨rfl, Nat.le_refl _, Nat.succ_pos _⟩⟩) _
      List.mem_cons_self
    rw [addrE h1]
    have hw := word_get committed point (j := 0) (.inr h2) (by simp) l.2.isLt
    exact ⟨by simpa using hw, h.1, h.2⟩
  read q hq := ⟨.inl hq, fun w hw hs ↦ slot_off (by
    obtain rfl : w = 0 := Nat.lt_one_iff.1 hw
    exact Nat.lt_trans hs (by decide)) hq⟩
  slot w hw q hs := by
    obtain rfl : w = 0 := Nat.lt_one_iff.1 hw
    have hs : InRange (0x3000000#64) 24 q := hs
    refine ⟨.inr (Nat.lt_trans hs (by decide)), fun ⟨l, hl, _, hq⟩ ↦ ?_⟩
    have hc : ∀ l ∈ runtimeSyms, gotLabel l ∈ labelsE ∧ idxAddr labelsE (gotLabel l) < 0x2000000 := by decide +kernel
    obtain ⟨h1, h2⟩ := hc l hl
    have e : gotAddr l = BitVec.ofNat 64 (idxAddr labelsE (gotLabel l)) := addrE h1
    have e' : (BitVec.ofNat 64 (idxAddr labelsE (gotLabel l))).toNat = idxAddr labelsE (gotLabel l) := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [e] at hq
    have h3 := (Sym.inRange_iff (by rw [e']; omega)).1 hq
    have h4 := (Sym.inRange_iff (by decide)).1 hs
    rw [e'] at h3
    have e0 : (0x3000000#64).toNat = 0x3000000 := rfl
    omega
  arr := by show (0x3000000#64).toNat + 128 * 1 ≤ 2 ^ 64; decide
  init w hw := by
    obtain rfl : w = 0 := Nat.lt_one_iff.1 hw
    have e : slotOf (ctxE rt m0).arr 0 + BitVec.ofNat 64 0 = BitVec.ofNat 64 0x3000000 := by
      show 0x3000000#64 + BitVec.ofNat 64 (128 * 0) + BitVec.ofNat 64 0 = _
      decide
    rw [e]
    refine wordAt_of_digits (by decide) fun i hi ↦ ?_
    refine (mem_get committed point (e := (0x3000000, 128, wbs [2 ^ 64 - 1])) List.mem_cons_self (i := i) (by show i < 128; omega)).trans ?_
    unfold wbs
    dsimp only
    rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
    rfl
  pos := Nat.one_pos
  small := by show 1 < 3002399751580331; decide

/-- **The premises of `slices_dispatch` on the job hold together**, for every runtime, committed array and point, on a host that has the code. -/
theorem slices_premises_sat (rt : Runtime) (m0 : MachineData) : ∃ (h : Host) (k : Nat) (x : Ctx) (job : Job) (J : BitVec 64 → Prop) (e : DataMem) (v : TaskEnv),
    x.rt = rt ∧ @Placed h code k ∧ @JobIn h k x (fun _ ↦ 0) True job J e ∧ @TaskEnv.Ok (@instLabelsOfHost h) v x.cenv x.R e ∧
      v.Model ⟨8, 25⟩ committed point ∧ job.tasks = ((⟨8, 25⟩ : Shape).n >>> 8) * 2 ^ (⟨8, 25⟩ : Shape).slotLog ∧ x.slots = 2 ^ (⟨8, 25⟩ : Shape).slotLog := by
  obtain ⟨k, hk⟩ := place_placed bytesE countE ownE apartE (f := fnE) List.mem_cons_self
  exact ⟨hostE, k, ctxE rt m0, { data := 0x2000000#64, vtable := 0, entry := Host.addrOf (k + 0), tasks := 1 }, _, memE committed point, envE committed point, rfl, hk,
    job_in committed point rt m0 k rfl rfl rfl, env_ok committed point, env_model committed point, by show 1 = _; decide, by show 1 = _; decide⟩

#guard_axioms slices_premises_sat

end

end

end ProverX64V3Clmul.KeccakGkr.SlotSlices.Sat
