module

public import ProverX64V3Clmul.Whir.Project.Contract
public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Sat
import ProverAsm.Heavy

/-!
# `Terms::project`: the premises of its claims hold together

`project_premises_sat`: for every runtime, any words of one lane of one block, any table of a pattern and any table of a ring there are a host that has the code of the job's five
functions, and a memory, in which `JobIn` holds with one task. The host and the memory are made up. They show that the premises do not contradict each other.
-/

namespace ProverX64V3Clmul.Whir.Project.Example

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceHost ProverAsm.Witness.ImageWindows
open ProverX64V3Clmul.KeccakGkr.SlotSlices.Sat (put put_get wbs)
open ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Contract.Whir (pairs8 nibbleTables)

set_option maxRecDepth 100000

@[expose] public section

/-! ## The host -/

def symOf (c : List Directive) : Label := match c.head? with
  | some (.label l) => l
  | _ => ""

theorem okT : fnOk (symOf BasisTermsClosure0.code) ".LBasisTermsClosure0" 1000003 4096 BasisTermsClosure0.code = true := by decide +kernel
theorem okP : fnOk (symOf ProjectClosure0.code) ".LProjectClosure0" 1000003 65536 ProjectClosure0.code = true := by decide +kernel
theorem okF : fnOk (symOf BasisFlush.code) ".LBasisFlush" 1000003 4096 BasisFlush.code = true := by decide +kernel
theorem okD : fnOk (symOf BasisProjectionProjection.code) ".LBasisProjectionProjection" 1000003 4096 BasisProjectionProjection.code = true := by decide +kernel
theorem okA : fnOk (symOf Isa.RustcRustAlloc.code) ".LRustcRustAlloc" 1000003 4096 Isa.RustcRustAlloc.code = true := by decide +kernel

def fnT : Fn := ⟨symOf BasisTermsClosure0.code, ".LBasisTermsClosure0", 1000003, 4096, _, okT⟩
def fnP : Fn := ⟨symOf ProjectClosure0.code, ".LProjectClosure0", 1000003, 65536, _, okP⟩
def fnF : Fn := ⟨symOf BasisFlush.code, ".LBasisFlush", 1000003, 4096, _, okF⟩
def fnD : Fn := ⟨symOf BasisProjectionProjection.code, ".LBasisProjectionProjection", 1000003, 4096, _, okD⟩
def fnA : Fn := ⟨symOf Isa.RustcRustAlloc.code, ".LRustcRustAlloc", 1000003, 4096, _, okA⟩

def fns : List Fn := [fnT, fnP, fnF, fnD, fnA]

/-- The data labels: the code's constants and the runtime's GOT slots. -/
def labels : List Label := consts.map (·.1) ++ runtimeSyms.map gotLabel

theorem bytes_ok : bytes (joined fns) ≤ ProverAsm.Witness.PlaceHost.dataAt := Nat.le_trans (joined_bytes fns) (by decide +kernel)
theorem count_ok : labels.length ≤ 2 ^ 20 := by decide +kernel
theorem own_ok : (fns.flatMap (·.own)).Nodup := by decide +kernel
theorem apart_ok : ∀ l ∈ labels, ownOf l ∉ fns.flatMap (·.own) := by decide +kernel

@[instance_reducible] def host : Host := placeHost fns labels bytes_ok count_ok

/-! ## The job -/

variable (sw : Fin 1024 → K) (lw fw : Fin 1024 → E)

/-- One claim, alone in its pattern, and one ring, on one block. -/
def exT : Tms where
  laneVars := 10
  lowVars := 10
  gamma := #[1]
  ranges := [(0, 1)]
  patterns := [⟨[], [0], Array.ofFn lw, #[true]⟩]
  rings := [⟨Array.ofFn fw, #[1], [], 0, 1⟩]
  repeats := #[false]

def exY : Lay where
  e := 0x2000000#64
  clo := 0x2010000#64
  bp := 0x2020000#64
  f := 0x2030000#64
  nrp := 0x2040000#64
  perp := 0x2050000#64
  nbp := 0x2060000#64
  lbp := 0x2070000#64
  lowp := 0x2080000#64
  ntp := 0x2090000#64
  tp := 0x20a0000#64
  sp := 0x2100000#64
  gp := 0x2110000#64
  rgp := 0x20b0000#64
  pp := 0x20c0000#64
  rp := 0x20d0000#64
  repp := 0x2120000#64
  cps _ := 0x20e0000#64
  wps _ := 0x2130000#64
  acs _ := 0x2140000#64
  ehp := 0x2150000#64
  nibp := 0x2160000#64
  buf := 0x3000000#64
  T := exT lw fw
  stack := Array.ofFn sw
  per := 1
  nR := 1
  n := 1

/-- Its words. -/
def objsL : List (BitVec 64 × List Nat) :=
  [(0x2000000#64, [0x2010000]), (0x2010000#64, [0x2020000, 0x2030000]), (0x2020000#64, [0x3000000]),
    (0x2030000#64, [0x2040000, 0x2050000, 0x2060000, 0x2100000, 1024, 0x2070000, 0x2080000, 0x20a0000, 0x2090000]), (0x2040000#64, [1]), (0x2050000#64, [1]),
    (0x2060000#64, [1]), (0x2070000#64, [1024]), (0x2080000#64, [10]), (0x2090000#64, [193]), (0x20a0008#64, [0x2110000, 1]), (0x20a0020#64, [0x20b0000, 1]),
    (0x20a0038#64, [0x20c0000, 1]), (0x20a0050#64, [0x20d0000, 1]), (0x20a0068#64, [0x2120000, 1]), (0x20a0078#64, [10, 10]), (0x20b0000#64, [0, 1]),
    (0x20d0020#64, [0x2160000, 3072, 128]), (0x20d0040#64, [0x2150000, 1]), (0x20d0070#64, [1]), (0x20c0020#64, [0x20e0000, 1]), (0x20c0050#64, [0x2130000, 128]),
    (0x20c0068#64, [0x2140000, 1]), (0x20e0000#64, [0])]

/-- Its bytes: an address, and the length. -/
def blksL : List (BitVec 64 × Nat) :=
  [(0x2100000#64, 8192), (0x2110000#64, 24), (0x2120000#64, 1), (0x2150000#64, 24), (0x2160000#64, 196608), (0x2130000#64, 24576), (0x2140000#64, 1)]

/-- The address of constant `i`. -/
def la (i : Nat) : Nat := 0x1000000 + 0x4000 * i

/-- The objects of the memory. -/
def ents : List (Nat × Nat × (Nat → UInt8)) :=
  (0x3000000, 24, fun _ ↦ 0) :: ((objsL.map fun o ↦ (o.1.toNat, 8 * o.2.length, wbs o.2)) ++
    (((exY sw lw fw).blks.map fun b ↦ (b.1.toNat, b.2.length, fun i ↦ b.2.getD i 0)) ++ consts.zipIdx.map fun c ↦ (la c.2, c.1.2.1.length, fun i ↦ c.1.2.1.getD i 0)))

/-- Their places. -/
def places : List (Nat × Nat) :=
  (0x3000000, 24) :: ((objsL.map fun o ↦ (o.1.toNat, 8 * o.2.length)) ++ ((blksL.map fun b ↦ (b.1.toNat, b.2)) ++ consts.zipIdx.map fun c ↦ (la c.2, c.1.2.1.length)))

/-- The memory. -/
def mem : DataMem := put (ents sw lw fw)

end

public section

theorem places_apart : KeccakGkr.SlotSlices.Sat.Apart places := by unfold KeccakGkr.SlotSlices.Sat.Apart; decide +kernel

theorem flat_len {α : Type} (l : List α) (f : α → List UInt8) (n : Nat) (h : ∀ a, (f a).length = n) : (l.flatMap f).length = l.length * n := by
  simp [List.length_flatMap, h]

theorem range_len (m n : Nat) (f : Nat → List UInt8) (h : ∀ a, (f a).length = n) : ((List.range m).flatMap f).length = m * n := by
  rw [flat_len _ _ _ h, List.length_range]

theorem length_pairs8 (t : Array E) : (pairs8 t).length = t.size / 8 * 192 := by
  unfold pairs8
  refine range_len _ _ _ fun g ↦ ?_
  simp only [List.length_append]
  rw [range_len 4 16 _ (fun j ↦ by rw [List.length_append, length_kBytes, length_kBytes]), range_len 4 16 _ (fun j ↦ by rw [List.length_append, length_kBytes, length_kBytes]),
    range_len 4 16 _ fun j ↦ by rw [List.length_append, length_kBytes, length_kBytes]]

theorem length_nibbleTables (w : Array E) : (nibbleTables w).length = w.size / 8 * 1536 := by
  unfold nibbleTables
  exact range_len _ _ _ fun c ↦ range_len 24 64 _ fun o ↦ range_len 2 32 _ fun h ↦ by simp

variable (sw : Fin 1024 → K) (lw fw : Fin 1024 → E)

theorem objs_eq : (exY sw lw fw).objs = objsL := by
  simp [Lay.objs, exY, exT, Lay.P, Lay.pat, Lay.ring, Lay.nT, ProverAsm.Model.Whir.StackOpen.Terms.nTerms, ProverAsm.Model.Whir.StackOpen.Terms.nBlocks,
    ProverAsm.Model.Whir.StackOpen.degreeE, objsL]

theorem blks_eq : (exY sw lw fw).blks.map (fun b ↦ (b.1, b.2.length)) = blksL := by
  have e1 : ((Array.ofFn sw).toList.flatMap K.toBytes).length = 8192 := by rw [flat_len _ _ 8 length_kBytes, Array.length_toList, Array.size_ofFn]
  have e2 : (nibbleTables (Array.ofFn fw)).length = 196608 := by rw [length_nibbleTables, Array.size_ofFn]
  have e3 : (pairs8 (Array.ofFn lw)).length = 24576 := by rw [length_pairs8, Array.size_ofFn]
  have e4 : ([(1 : E)].flatMap E.toBytes).length = 24 := by rw [flat_len _ _ 24 length_eBytes]; rfl
  have h : (exY sw lw fw).blks = [(0x2100000#64, (Array.ofFn sw).toList.flatMap K.toBytes), (0x2110000#64, [(1 : E)].flatMap E.toBytes), (0x2120000#64, [0]),
      (0x2150000#64, [(1 : E)].flatMap E.toBytes), (0x2160000#64, nibbleTables (Array.ofFn fw)), (0x2130000#64, pairs8 (Array.ofFn lw)), (0x2140000#64, [1])] := rfl
  rw [h]
  simp only [List.map_cons, List.map_nil, e1, e2, e3, e4, List.length_cons, List.length_nil, blksL]

theorem places_eq : (ents sw lw fw).map (fun e ↦ (e.1, e.2.1)) = places := by
  unfold ents places
  rw [← blks_eq sw lw fw]
  simp only [List.map_cons, List.map_append, List.map_map]
  rfl

theorem mem_get {e : Nat × Nat × (Nat → UInt8)} (he : e ∈ ents sw lw fw) {i : Nat} (hi : i < e.2.1) :
    (mem sw lw fw).get? (BitVec.ofNat 64 e.1 + BitVec.ofNat 64 i) = some (e.2.2 i) :=
  put_get _ (by rw [places_eq]; exact places_apart) e he i hi

theorem place_ok {s : Nat × Nat} (h : s ∈ places) (hp : 0 < s.2) : (BitVec.ofNat 64 s.1).toNat = s.1 ∧ s.1 + s.2 ≤ 2 ^ 64 := by
  have := places_apart.1 s h
  exact ⟨by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega), this⟩

theorem ofNat_toNat' (a : BitVec 64) : BitVec.ofNat 64 a.toNat = a := by simp

theorem add_off (a : BitVec 64) (i j : Nat) : a + BitVec.ofNat 64 i + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (i + j) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem objsL_ok : ∀ o ∈ objsL, 0 < o.2.length ∧ ∀ v ∈ o.2, v < 2 ^ 64 := by decide +kernel

theorem obj_mem {o : BitVec 64 × List Nat} (ho : o ∈ objsL) : (o.1.toNat, 8 * o.2.length, wbs o.2) ∈ ents sw lw fw :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (f := fun o : BitVec 64 × List Nat ↦ (o.1.toNat, 8 * o.2.length, wbs o.2)) ho))

theorem ent_place {e : Nat × Nat × (Nat → UInt8)} (he : e ∈ ents sw lw fw) : (e.1, e.2.1) ∈ places := by
  rw [← places_eq sw lw fw]; exact List.mem_map_of_mem (f := fun e : Nat × Nat × (Nat → UInt8) ↦ (e.1, e.2.1)) he

theorem obj_ok {o : BitVec 64 × List Nat} (ho : o ∈ objsL) : NoWrap o.1 (8 * o.2.length) ∧
    ∀ i < o.2.length, WordAt (mem sw lw fw) (o.1 + BitVec.ofNat 64 (8 * i)) 8 (o.2.getD i 0) := by
  obtain ⟨h0, hv⟩ := objsL_ok o ho
  have hm := obj_mem sw lw fw ho
  refine ⟨(place_ok (ent_place sw lw fw hm) (by show 0 < 8 * _; omega)).2, fun j hj ↦ ?_⟩
  refine wordAt_of_digits (by rw [List.getD_eq_getElem _ _ hj]; exact hv _ (List.getElem_mem hj)) fun i hi ↦ ?_
  have := mem_get sw lw fw hm (i := 8 * j + i) (by show _ < 8 * o.2.length; omega)
  rw [ofNat_toNat'] at this
  rw [add_off, this]
  show some (UInt8.ofNat (o.2.getD ((8 * j + i) / 8) 0 / 256 ^ ((8 * j + i) % 8))) = _
  rw [show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega]

section
attribute [local instance] host

theorem const_addr : ∀ c ∈ consts.zipIdx, addrOf c.1.1 = BitVec.ofNat 64 (la c.2) := fun c hc ↦ by
  have h : ∀ c ∈ consts.zipIdx, c.1.1 ∈ labels ∧ idxAddr labels c.1.1 = la c.2 := by decide +kernel
  obtain ⟨h1, h2⟩ := h c hc
  exact (place_data bytes_ok count_ok own_ok apart_ok h1).trans (by rw [h2])

theorem reg_ent {b : BitVec 64 × List UInt8} (hb : b ∈ (exY sw lw fw).regs) : ∃ e ∈ ents sw lw fw, b.1 = BitVec.ofNat 64 e.1 ∧ e.2.1 = b.2.length ∧ ∀ i, e.2.2 i = b.2.getD i 0 := by
  rcases List.mem_append.1 hb with hb | hb
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem
      (f := fun b : BitVec 64 × List UInt8 ↦ (b.1.toNat, b.2.length, fun i ↦ b.2.getD i 0)) hb))), (ofNat_toNat' _).symm, rfl, fun _ ↦ rfl⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hc
    have hm : (c, i) ∈ consts.zipIdx := List.mem_zipIdx_iff_getElem?.2 (by rw [List.getElem?_eq_getElem hi, e])
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem
      (f := fun c : (Label × List UInt8 × Nat) × Nat ↦ (la c.2, c.1.2.1.length, fun i ↦ c.1.2.1.getD i 0)) hm))), const_addr _ hm, rfl, fun _ ↦ rfl⟩

theorem regs_pos : ∀ s ∈ places, 0 < s.2 := by decide +kernel

theorem reg_ok {b : BitVec 64 × List UInt8} (hb : b ∈ (exY sw lw fw).regs) : NoWrap b.1 b.2.length ∧ BytesAt (mem sw lw fw) b.1 b.2 := by
  obtain ⟨e, he, e1, e2, e3⟩ := reg_ent sw lw fw hb
  have hp := ent_place sw lw fw he
  have := place_ok hp (regs_pos _ hp)
  refine ⟨by unfold NoWrap; rw [e1, this.1, ← e2]; exact this.2, fun i hi ↦ ?_⟩
  rw [e1, mem_get sw lw fw he (by omega), e3, List.getD_eq_getElem _ _ hi]

theorem lay_in : (exY sw lw fw).In (mem sw lw fw) where
  objs o ho := obj_ok sw lw fw (by rw [← objs_eq sw lw fw]; exact ho)
  regs b hb := reg_ok sw lw fw hb
  aligned c hc := by
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hc
    have hm : (c, i) ∈ consts.zipIdx := List.mem_zipIdx_iff_getElem?.2 (by rw [List.getElem?_eq_getElem hi, e])
    have h : ∀ c ∈ consts.zipIdx, (BitVec.ofNat 64 (la c.2)).toNat % c.1.2.2 = 0 := by decide +kernel
    rw [const_addr _ hm]
    exact h _ hm

/-- A byte that a claim reads is not in the output. -/
theorem out_off {q : BitVec 64} (h : InRange (0x3000000#64) 24 q) : ¬ (exY sw lw fw).Rd q := fun hq ↦ by
  have key : ∃ s ∈ places.tail, InRange (BitVec.ofNat 64 s.1) s.2 q := by
    rcases hq with ⟨o, ho, hq⟩ | ⟨b, hb, hq⟩
    · rw [objs_eq] at ho
      exact ⟨(o.1.toNat, 8 * o.2.length), List.mem_append_left _ (List.mem_map_of_mem (f := fun o : BitVec 64 × List Nat ↦ (o.1.toNat, 8 * o.2.length)) ho),
        by rw [ofNat_toNat']; exact hq⟩
    · rcases List.mem_append.1 hb with hb | hb
      · refine ⟨(b.1.toNat, b.2.length), List.mem_append_right _ (List.mem_append_left _ ?_), by rw [ofNat_toNat']; exact hq⟩
        rw [← blks_eq sw lw fw, List.map_map]
        exact List.mem_map_of_mem (f := fun b : BitVec 64 × List UInt8 ↦ (b.1.toNat, b.2.length)) hb
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
        obtain ⟨i, hi, e⟩ := List.getElem_of_mem hc
        have hm : (c, i) ∈ consts.zipIdx := List.mem_zipIdx_iff_getElem?.2 (by rw [List.getElem?_eq_getElem hi, e])
        refine ⟨(la i, c.2.1.length), List.mem_append_right _ (List.mem_append_right _
          (List.mem_map_of_mem (f := fun c : (Label × List UInt8 × Nat) × Nat ↦ (la c.2, c.1.2.1.length)) hm)), ?_⟩
        rw [← const_addr _ hm]; exact hq
  obtain ⟨s, hs, hq⟩ := key
  have hm : s ∈ places := List.mem_of_mem_tail hs
  obtain ⟨n1, n2⟩ := place_ok hm (regs_pos _ hm)
  have h1 := (Sym.inRange_iff (by rw [n1]; exact n2)).1 hq
  have h2 := (Sym.inRange_iff (by decide)).1 h
  rw [n1] at h1
  have h3 : 0x3000000 + 24 ≤ s.1 ∨ s.1 + s.2 ≤ 0x3000000 := (List.pairwise_cons.1 places_apart.2).1 s hs
  have e : (0x3000000#64).toNat = 0x3000000 := rfl
  omega

theorem shape_ok : Shape (exY sw lw fw) 1 where
  low := rfl
  lane := show 10 ≤ 10 ∧ 10 < 64 by decide
  tasks := rfl
  stack := by simp [exY, exT]
  per := ⟨Nat.one_pos, Nat.le_refl _⟩
  cuts := show 0 < 1 ∧ (1 - 1) * 1 < 2 ^ (10 - 10) by decide
  pats := Nat.one_pos
  pat i hi := by
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    exact ⟨Array.size_ofFn, rfl, fun c hc ↦ by rw [List.mem_singleton.1 hc]; exact Nat.one_pos⟩
  gamma := rfl
  rings := rfl
  ring := ⟨Array.size_ofFn, rfl, rfl⟩
  small := show 2 ^ (10 - 10) * 1 < 2 ^ 58 ∧ 1 < 2 ^ 58 by decide

theorem job_in (rt : Runtime) (kt : Nat) {job : Job} (hd : job.data = 0x2000000#64) (he : job.entry = Host.addrOf (kt + 0)) (ht : job.tasks = 1) :
    JobIn kt (exY sw lw fw) rt (frames + rt.budget) job (fun q ↦ (exY sw lw fw).Rd q ∨ InRange (0x3000000#64) 24 q) (mem sw lw fw) := by
  have e0 : (exY sw lw fw).outA 0 = 0x3000000#64 := by show 0x3000000#64 + BitVec.ofNat 64 (24 * 0) = _; decide
  exact {
    data := hd, entry := he, tasks := ht, room := Nat.le_refl _, lay := lay_in sw lw fw, shape := ⟨1, shape_ok sw lw fw⟩
    outNw := by show NoWrap (0x3000000#64) (24 * 1); unfold NoWrap; decide
    read := fun q hq ↦ ⟨.inl hq, fun t ht hs ↦ by obtain rfl : t = 0 := Nat.lt_one_iff.1 ht; rw [e0] at hs; exact out_off sw lw fw hs hq⟩
    out := fun t ht q hs ↦ by
      obtain rfl : t = 0 := Nat.lt_one_iff.1 ht
      rw [e0] at hs
      refine ⟨.inr hs, fun ⟨l, hl, _, hq⟩ ↦ ?_⟩
      have hc : ∀ l ∈ runtimeSyms, gotLabel l ∈ labels ∧ idxAddr labels (gotLabel l) < 0x2000000 := by decide +kernel
      obtain ⟨h1, h2⟩ := hc l hl
      have e : gotAddr l = BitVec.ofNat 64 (idxAddr labels (gotLabel l)) := place_data bytes_ok count_ok own_ok apart_ok h1
      have e' : (BitVec.ofNat 64 (idxAddr labels (gotLabel l))).toNat = idxAddr labels (gotLabel l) := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      rw [e] at hq
      have h3 := (Sym.inRange_iff (by rw [e']; omega)).1 hq
      have h4 := (Sym.inRange_iff (by decide)).1 hs
      rw [e'] at h3
      have e0 : (0x3000000#64).toNat = 0x3000000 := rfl
      omega }

/-- **The premises of `ProjectClaims` hold together**, for every runtime, all words of a lane and all tables. -/
theorem project_premises_sat (rt : Runtime) : ∃ (h : Host) (kt kp kf kd ka : Nat) (y : Lay) (S : Nat) (job : Job) (J : BitVec 64 → Prop) (e : DataMem),
    @NativeRustcX64.Placed h BasisTermsClosure0.code kt ∧ @NativeRustcX64.Placed h ProjectClosure0.code kp ∧ @NativeRustcX64.Placed h BasisFlush.code kf ∧
      @NativeRustcX64.Placed h BasisProjectionProjection.code kd ∧ @NativeRustcX64.Placed h Isa.RustcRustAlloc.code ka ∧ @JobIn h kt y rt S job J e ∧
      y.stack = Array.ofFn sw ∧ (y.pat 0).low = Array.ofFn lw ∧ y.ring.fold = Array.ofFn fw ∧ job.tasks = 1 := by
  have pl : ∀ f ∈ fns, ∃ k, @NativeRustcX64.Placed host f.code k := fun f hf ↦ place_placed bytes_ok count_ok own_ok apart_ok hf
  obtain ⟨kt, h1⟩ := pl fnT (by simp [fns])
  obtain ⟨kp, h2⟩ := pl fnP (by simp [fns])
  obtain ⟨kf, h3⟩ := pl fnF (by simp [fns])
  obtain ⟨kd, h4⟩ := pl fnD (by simp [fns])
  obtain ⟨ka, h5⟩ := pl fnA (by simp [fns])
  exact ⟨host, kt, kp, kf, kd, ka, exY sw lw fw, _, { data := 0x2000000#64, vtable := 0, entry := Host.addrOf (kt + 0), tasks := 1 }, _, mem sw lw fw, h1, h2, h3, h4, h5,
    job_in sw lw fw rt kt rfl rfl rfl, rfl, rfl, rfl, rfl⟩

#guard_axioms project_premises_sat

end

end

end ProverX64V3Clmul.Whir.Project.Example
