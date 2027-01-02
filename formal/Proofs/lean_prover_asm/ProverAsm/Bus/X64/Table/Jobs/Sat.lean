module

public import ProverAsm.Bus.X64.Table.Jobs.Fold
public import ProverAsm.Bus.X64.Table.Jobs.Expand
public import ProverAsm.Bus.X64.Table.Jobs.Evals
public import ProverAsm.Witness.PlaceHost
public import ProverAsm.Witness.BusEntry
import ProverAsm.Heavy
import all ProverAsm.Contract.Bus.Lanes
public meta import ProverAsm.Bus.X64.Table.Jobs.Evals
public meta import ProverAsm.Bus.X64.Table.Jobs.Fold
public meta import ProverAsm.Witness.SeqHost

/-!
# The premises of the three jobs hold together

`jobs_sat`: for every runtime there are one host, which has the code of the three jobs and of all that they call, and one memory, in which each job's
premises (`In`, `Entered`, `Places`, and `GotClear` of the third) hold: a table of sixteen rows with one column of zeros, whose summand is a linear form in that column, two workers, and
one task a job. The host and the memory are made up. They show that the premises do not contradict each other, and give no premise of a dispatch to any
caller.
-/

namespace ProverAsm.Bus.X64.Table.Sat

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Model.Table ProverAsm.Contract.Commit.MleEvalPar
open ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceHost ProverAsm.Witness.ImageWindows
open ProverAsm.Witness.Commit (Ent storeAll LayOk holdsAt_storeAll w z)

set_option maxRecDepth 100000

@[expose] public section

/-! ## The host -/

def symOf (c : List Directive) : Label := match c.head? with
  | some (.label l) => l
  | _ => ""

theorem okA : fnOk (symOf ProverX64V3Clmul.Bus.Closure6Closure0Closure1.code) ".LClosure6Closure0Closure1" 1000003 8192 ProverX64V3Clmul.Bus.Closure6Closure0Closure1.code = true := by decide +kernel
theorem okB : fnOk (symOf ProverX64V3Clmul.Bus.ExpandClosure2.code) ".LExpandClosure2" 1000003 8192 ProverX64V3Clmul.Bus.ExpandClosure2.code = true := by decide +kernel
theorem okC : fnOk (symOf ProverX64V3Clmul.Bus.FoldAndMessageClosure0Closure1.code) ".LFoldAndMessageClosure0Closure1" 1000003 8192 ProverX64V3Clmul.Bus.FoldAndMessageClosure0Closure1.code = true := by decide +kernel
theorem okD : fnOk (symOf ProverX64V3Clmul.Bus.Closure0Closure0Closure02.code) ".LBusClosure0Closure0Closure02" 1000003 8192 ProverX64V3Clmul.Bus.Closure0Closure0Closure02.code = true := by decide +kernel
theorem okE : fnOk (symOf ProverX64V3Clmul.Field.MultilinearMleEval.code) ".LMultilinearMleEval" 1000003 8192 ProverX64V3Clmul.Field.MultilinearMleEval.code = true := by decide +kernel
theorem okF : fnOk (symOf ProverX64V3Clmul.Field.MultilinearPackedEq.code) ".LMultilinearPackedEq" 1000003 8192 ProverX64V3Clmul.Field.MultilinearPackedEq.code = true := by decide +kernel
theorem okG : fnOk (symOf ProverX64V3Clmul.Field.MultilinearFoldLadder.code) ".LMultilinearFoldLadder" 1000003 8192 ProverX64V3Clmul.Field.MultilinearFoldLadder.code = true := by decide +kernel
theorem okH : fnOk (symOf ProverX64V3Clmul.Field.MultilinearFillEqTable.code) ".LMultilinearFillEqTable" 1000003 8192 ProverX64V3Clmul.Field.MultilinearFillEqTable.code = true := by decide +kernel
theorem okI : fnOk (symOf ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code) ".LMultilinearFillEqDoubling" 1000003 8192 ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code = true := by decide +kernel

def fnA : Fn := ⟨symOf ProverX64V3Clmul.Bus.Closure6Closure0Closure1.code, ".LClosure6Closure0Closure1", 1000003, 8192, _, okA⟩
def fnB : Fn := ⟨symOf ProverX64V3Clmul.Bus.ExpandClosure2.code, ".LExpandClosure2", 1000003, 8192, _, okB⟩
def fnC : Fn := ⟨symOf ProverX64V3Clmul.Bus.FoldAndMessageClosure0Closure1.code, ".LFoldAndMessageClosure0Closure1", 1000003, 8192, _, okC⟩
def fnD : Fn := ⟨symOf ProverX64V3Clmul.Bus.Closure0Closure0Closure02.code, ".LBusClosure0Closure0Closure02", 1000003, 8192, _, okD⟩
def fnE : Fn := ⟨symOf ProverX64V3Clmul.Field.MultilinearMleEval.code, ".LMultilinearMleEval", 1000003, 8192, _, okE⟩
def fnF : Fn := ⟨symOf ProverX64V3Clmul.Field.MultilinearPackedEq.code, ".LMultilinearPackedEq", 1000003, 8192, _, okF⟩
def fnG : Fn := ⟨symOf ProverX64V3Clmul.Field.MultilinearFoldLadder.code, ".LMultilinearFoldLadder", 1000003, 8192, _, okG⟩
def fnH : Fn := ⟨symOf ProverX64V3Clmul.Field.MultilinearFillEqTable.code, ".LMultilinearFillEqTable", 1000003, 8192, _, okH⟩
def fnI : Fn := ⟨symOf ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code, ".LMultilinearFillEqDoubling", 1000003, 8192, _, okI⟩

/-- The code of the three jobs, and of all that they call. -/
def fns : List Fn := [fnA, fnB, fnC, fnD, fnE, fnF, fnG, fnH, fnI]

/-- The data labels: the constants, `WORKER_ID`'s `tls_index`, the runtime's GOT slots. -/
def labels : List Label :=
  [".LCPI355_0", ".LCPI356_0", ".LCPI358_0", ".LCPI751_0", ".LCPI758_0", ".LCPI758_1", ".LCPI761_0", ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51",
    workerIdTlsIndexLabel] ++ runtimeSyms.map gotLabel

theorem bytes_ok : bytes (joined fns) ≤ ProverAsm.Witness.PlaceHost.dataAt := Nat.le_trans (joined_bytes fns) (by decide +kernel)
theorem count_ok : labels.length ≤ 2 ^ 20 := by heavy_decide
theorem own_ok : (fns.flatMap (·.own)).Nodup := by decide +kernel
theorem apart_ok : ∀ l ∈ labels, ownOf l ∉ fns.flatMap (·.own) := by decide +kernel

@[instance_reducible] def host : Host := placeHost fns labels bytes_ok count_ok

/-! ## The jobs -/

/-- The table's summand: its one column, with the coefficient zero. -/
def s1 : Summand := ⟨0, [(0, 0)], [], [0]⟩

/-- The column: sixteen zeros. -/
def col : List K := List.replicate 16 0

/-- `expand`'s job: eight rows a half. -/
def y1 : ExpandJob where
  data := 0x2000000#64
  view := 0x2000100#64
  run := 0x2000200#64
  isc := 0x2000300#64
  zeroA := 0x2000400#64
  nA := 0x2000500#64
  mrc := 0x2000600#64
  chunks := 0x2000700#64
  fcl := 0x2000800#64
  blocksA := 0x2000900#64
  form := 0x2000a00#64
  nB := 0x2000b00#64
  colsP := 0x2000c00#64
  halfA := 0x2000d00#64
  widthA := 0x2000e00#64
  ent := 0x2000f00#64
  eqrP := 0x2001000#64
  linV := 0x2001100#64
  linP := 0x2001200#64
  rightsV := 0x2001300#64
  rightsP := 8#64
  rightP _ := 0
  groupsP := 8#64
  usedP := 0x2001400#64
  colP _ := 0x2001500#64
  slots := 0x2002000#64
  base := 0x2003000#64
  T := 2
  s := s1
  cols := [col]
  half := 8
  eqr := List.replicate 8 0

/-- `fold_and_message`'s job: sixteen rows a half. -/
def y2 : FoldJob where
  data := 0x2004000#64
  view := 0x2004100#64
  run := 0x2004200#64
  mrc := 0x2004300#64
  fcl := 0x2004400#64
  chunks := 0x2004500#64
  widthA := 0x2004600#64
  blocksA := 0x2004700#64
  rA := 0x2004800#64
  eqrP := 0x2004900#64
  atOneA := 0x2004a00#64
  slots := 0x2005000#64
  base := 0x2003000#64
  T := 2
  s := s1
  state _ := zero8
  r := 0
  half := 16
  eqr := List.replicate 8 0
  atOne := false

/-- The job of the column's value. -/
def y3 : EvalsJob where
  data := 0x2006000#64
  w := 0x2006100#64
  o := 0x2006200#64
  clo := 0x2006300#64
  out := 0x2006400#64
  slice := 0x2006500#64
  colP _ := 0x2001500#64
  chiP := 0x2006600#64
  cols := [col]
  point := List.replicate 4 0

/-! ## The memory -/

/-- The bytes of an object's words. -/
def ws (l : List Nat) : List UInt8 := l.flatMap w

/-- The address of the label `i` of the list. -/
def la (i : Nat) : BitVec 64 := BitVec.ofNat 64 (0x1000000 + 0x4000 * i)

/-- The chains' objects, each once. -/
def chainEnts (o : Chain) : List Ent := (o.filter fun x ↦ 0x2000000 ≤ x.1.toNat).map fun x ↦ (x.1, 8 * x.2.length, ws x.2)

/-- The constants. -/
def consts : List Ent :=
  [(la 0, 32, reduceNibbles ++ reduceNibbles), (la 1, 32, reduceNibbles ++ reduceNibbles), (la 2, 32, reduceNibbles ++ reduceNibbles)] ++
    ((mleEvalTables.zipIdx 3).map fun t ↦ (la t.2, t.1.2.length, t.1.2)) ++ [(la 8, 16, z 16)]

/-- The zero data, the slots, the state and the output. -/
def datas : List Ent :=
  [(0x2000400, 64, z 64), (0x2001000, 192, z 192), (0x2001200, 256, z 256), (0x2001500, 128, z 128), (0x2002000, 2560, w (2 ^ 64 - 1) ++ z 1272 ++ w (2 ^ 64 - 1) ++ z 1272),
    (0x2003000, 768, z 768), (0x2004800, 192, z 192), (0x2004900, 192, z 192), (0x2004a00, 1, [0]), (0x2005000, 1792, z 1792), (0x2006400, 24, z 24),
    (0x2006600, 96, z 96)]

def ents : List Ent := consts ++ datas ++ chainEnts y1.chain ++ chainEnts y2.chain ++ chainEnts y3.chain

theorem lay_ok : LayOk (ents.map fun e ↦ (e.1, e.2.1)) := by heavy_decide

theorem len_ok : ∀ e ∈ ents, e.2.2.length = e.2.1 := by heavy_decide

/-- The memory. -/
@[irreducible] def mem : DataMem := storeAll {} ents

end

public section

theorem holds {e : Ent} (h : e ∈ ents) : BytesAt mem e.1 e.2.2 := by
  unfold mem
  exact holdsAt_storeAll ents {} len_ok lay_ok e h

/-- Bytes `o` to `o + n` of an object. -/
theorem sub {a : BitVec 64} {n : Nat} {bs : List UInt8} (h : (a, n, bs) ∈ ents) (o : Nat) (l : List UInt8) (hl : (bs.drop o).take l.length = l)
    (ho : o + l.length ≤ bs.length) : BytesAt mem (off a o) l := fun i hi ↦ by
  have := holds h (o + i) (show o + i < bs.length by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  refine this.trans (congrArg some ?_)
  have e : l[i] = ((bs.drop o).take l.length)[i]'(by rw [hl]; exact hi) := List.getElem_of_eq hl.symm hi
  rw [e, List.getElem_take, List.getElem_drop]

theorem ws_length (l : List Nat) : (ws l).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : ws (a :: l) = w a ++ ws l := rfl
    rw [this, List.length_append, ih, NativeRustc.length_wordBytes, List.length_cons]
    omega

theorem ws_word : ∀ (l : List Nat) (i : Nat) (h : i < l.length), ((ws l).drop (8 * i)).take 8 = w l[i]
  | a :: l, 0, _ => by
    have : ws (a :: l) = w a ++ ws l := rfl
    rw [this, Nat.mul_zero, List.drop_zero]
    exact List.take_left' (NativeRustc.length_wordBytes _)
  | a :: l, i + 1, h => by
    have : ws (a :: l) = w a ++ ws l := rfl
    rw [this, show 8 * (i + 1) = (w a).length + 8 * i by rw [NativeRustc.length_wordBytes]; omega, List.drop_append]
    have e : (w a).drop ((w a).length + 8 * i) = [] := List.drop_eq_nil_of_le (by omega)
    rw [e, Nat.add_sub_cancel_left]
    exact ws_word l i (Nat.lt_of_succ_lt_succ h)

/-- **A chain's words are in memory.** -/
theorem chain_at {o : Chain} (h : ∀ x ∈ o, x.2 = [] ∨ (x.1, 8 * x.2.length, ws x.2) ∈ ents ∧ ∀ v ∈ x.2, v < 2 ^ 64) : o.At mem := fun x hx i hi ↦ by
  rcases h x hx with h | ⟨h, hv⟩
  · rw [h] at hi; exact absurd hi (Nat.not_lt_zero _)
  have := sub h (8 * i) (w x.2[i]) (by rw [NativeRustc.length_wordBytes]; exact ws_word _ _ hi) (by rw [NativeRustc.length_wordBytes, ws_length]; omega)
  have h8 := ProverAsm.Witness.TranscriptTier.wordAt8 this
  rwa [Nat.toUInt64, UInt64.toNat_ofNat_of_lt' (hv _ (List.getElem_mem hi))] at h8

/-- Zero bytes are zero vectors. -/
theorem x8_zero {a : BitVec 64} (h : BytesAt mem a (z 192)) : X8At mem a zero8 := by
  have e : regBytes (ProverAsm.FieldLanes.F192x4.load fun _ ↦ 0).regs = z 96 := by decide +kernel
  have h1 : ∀ o, o + 96 ≤ 192 → BytesAt mem (off a o) (z 96) := fun o ho i hi ↦ by
    have hi' : i < 96 := by rwa [List.length_replicate] at hi
    have := h (o + i) (by rw [List.length_replicate]; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
    exact this.trans (by rw [List.getElem_replicate, List.getElem_replicate])
  have h0 := h1 0 (by decide)
  rw [show off a 0 = a from BitVec.add_zero a] at h0
  exact ⟨x4At_load (e := fun _ ↦ 0) (by rw [e]; exact h0), x4At_load (e := fun _ ↦ 0) (by rw [e]; exact h1 96 (by decide))⟩

section
attribute [local instance] host

theorem addr_label {i : Nat} {l : Label} (h : labels[i]? = some l) (hi : labels.idxOf l = i) : addrOf l = la i := by
  have hl := List.mem_of_getElem? h
  rw [show addrOf l = BitVec.ofNat 64 (idxAddr labels l) from place_data bytes_ok count_ok own_ok apart_ok hl, idxAddr, hi]
  rfl

theorem addr_0 : addrOf ".LCPI355_0" = la 0 := addr_label (by decide +kernel) (by decide +kernel)
theorem addr_1 : addrOf ".LCPI356_0" = la 1 := addr_label (by decide +kernel) (by decide +kernel)
theorem addr_2 : addrOf ".LCPI358_0" = la 2 := addr_label (by decide +kernel) (by decide +kernel)
theorem addr_3 : addrOf ".LCPI751_0" = la 3 := addr_label (by decide +kernel) (by decide +kernel)
theorem addr_4 : addrOf ".LCPI758_0" = la 4 := addr_label (by decide +kernel) (by decide +kernel)
theorem addr_5 : addrOf ".LCPI758_1" = la 5 := addr_label (by decide +kernel) (by decide +kernel)
theorem addr_6 : addrOf ".LCPI761_0" = la 6 := addr_label (by decide +kernel) (by decide +kernel)
theorem addr_7 : addrOf ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51" = la 7 := addr_label (by decide +kernel) (by decide +kernel)
theorem addr_8 : addrOf workerIdTlsIndexLabel = la 8 := addr_label (by decide +kernel) (by decide +kernel)

/-- A constant is in memory. -/
theorem table_at {t : Label × List UInt8} {i n : Nat} (ha : addrOf t.1 = la i) (h : (la i, n, t.2) ∈ ents) (hal : (la i).toNat % tableAlign t.1 = 0) :
    TableDataAt mem t := ⟨by rw [show (Kraken.label! t.1).toBitVec = la i from ha]; exact holds h,
      by rw [show (Kraken.label! t.1).toBitVec = la i from ha]; exact hal⟩

/-- The `tls_index`'s offset is zero. -/
theorem idx_at : WordAt mem (addrOf workerIdTlsIndexLabel + 8#64) 8 0 := by
  rw [addr_8]
  have := ProverAsm.Witness.TranscriptTier.wordAt8 (w := 0) (sub (a := la 8) (n := 16) (bs := z 16) (by decide +kernel) 8 _ (by decide +kernel) (by decide +kernel))
  exact this

/-! ## Where the bytes are -/

/-- Regions by their numbers. -/
def reg' (r : Nat × Nat) : BitVec 64 × Nat := (BitVec.ofNat 64 r.1, r.2)

/-- Two lists of regions, all below `2 ^ 64`, each of the one apart from each of the other. -/
def apartB (A B : List (BitVec 64 × Nat)) : Bool :=
  (A ++ B).all (fun r ↦ r.1.toNat + r.2 ≤ 2 ^ 64) && A.all fun r ↦ B.all fun r' ↦ r.1.toNat + r.2 ≤ r'.1.toNat || r'.1.toNat + r'.2 ≤ r.1.toNat

theorem apart_of {A B : List (BitVec 64 × Nat)} (h : apartB A B = true) {q : BitVec 64} (ha : InRegions A q) : ¬ InRegions B q := fun ⟨r', hr', hq'⟩ ↦ by
  obtain ⟨r, hr, hq⟩ := ha
  simp only [apartB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  have h1 := (Sym.inRange_iff (h.1 r (List.mem_append_left _ hr))).1 hq
  have h2 := (Sym.inRange_iff (h.1 r' (List.mem_append_right _ hr'))).1 hq'
  have := h.2 r hr r' hr'
  omega

/-- The GOT slots are below the jobs' data. -/
theorem got_low {q : BitVec 64} (h : HeapGot q) : q.toNat < 0x2000000 := by
  obtain ⟨l, hl, -, hq⟩ := h
  have hc : ∀ l ∈ runtimeSyms, gotLabel l ∈ labels ∧ idxAddr labels (gotLabel l) + 8 ≤ 0x2000000 := by decide +kernel
  obtain ⟨h1, h2⟩ := hc l hl
  have e : gotAddr l = BitVec.ofNat 64 (idxAddr labels (gotLabel l)) := place_data bytes_ok count_ok own_ok apart_ok h1
  have e' : (gotAddr l).toNat = idxAddr labels (gotLabel l) := by rw [e, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have := (Sym.inRange_iff (by rw [e']; omega)).1 hq
  omega

/-- **Where a job's bytes lie, from its regions**: `V` the slots', `P` the outputs'. -/
theorem places_of {T n : Nat} {O Vr Pr : List (BitVec 64 × Nat)} {objs : List (BitVec 64 × Nat)} {V : Nat → BitVec 64 → Prop} {P : Claim → BitVec 64 → Prop}
    (ho : objs = O) (hn : O.all (fun r ↦ r.1.toNat + r.2 ≤ 2 ^ 64) = true) (hV : ∀ w < T, ∀ q, V w q → InRegions Vr q)
    (hP : ∀ c, ClaimOf T n c → ∀ q, P c q → InRegions Pr q) (h1 : apartB (Vr ++ Pr) O = true) (h2 : apartB Pr Vr = true)
    (h3 : (Vr ++ Pr).all (fun r ↦ 0x2000000 ≤ r.1.toNat) = true) : Places T n (InRegions (O ++ Vr ++ Pr)) objs V P := by
  subst ho
  have app : ∀ {A B : List (BitVec 64 × Nat)} {q : BitVec 64}, InRegions A q → InRegions (A ++ B) q := fun ⟨r, h, h'⟩ ↦ ⟨r, List.mem_append_left _ h, h'⟩
  have app' : ∀ {A B : List (BitVec 64 × Nat)} {q : BitVec 64}, InRegions B q → InRegions (A ++ B) q := fun ⟨r, h, h'⟩ ↦ ⟨r, List.mem_append_right _ h, h'⟩
  have low : ∀ q, InRegions (Vr ++ Pr) q → ¬ HeapGot q := fun q ⟨r, hr, hq⟩ hg ↦ by
    have hl := got_low hg
    have hb : ∀ r ∈ Vr ++ Pr, r.1.toNat + r.2 ≤ 2 ^ 64 := fun r hr ↦ by
      simp only [apartB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h1
      exact h1.1 r (List.mem_append_left _ hr)
    have h := (Sym.inRange_iff (hb r hr)).1 hq
    have : 0x2000000 ≤ r.1.toNat := by
      have := List.all_eq_true.1 h3 r hr
      exact of_decide_eq_true this
    omega
  exact {
    noWrap := fun r hr ↦ by
      have : decide (r.1.toNat + r.2 ≤ 2 ^ 64) = true := List.all_eq_true.1 hn r hr
      show r.1.toNat + r.2 ≤ 2 ^ 64
      exact of_decide_eq_true this
    read := fun q hq ↦ app (app hq)
    slot := fun w hw q hq ↦ ⟨app (app' (hV w hw q hq)), low q (app (hV w hw q hq)), apart_of h1 (app (hV w hw q hq))⟩
    own := fun c hc q hq ↦ ⟨app' (hP c hc q hq), low q (app' (hP c hc q hq)), apart_of h1 (app' (hP c hc q hq)),
      fun w hw hv ↦ apart_of h2 (hP c hc q hq) (hV w hw q hv)⟩ }

/-- With one task, a claim's task is the first. -/
theorem task_zero {T : Nat} {c : Claim} (hc : ClaimOf T 1 c) {t : Nat} (ht : t ∈ tasksOf c) : t = 0 := by
  simp only [tasksOf, List.mem_range'_1] at ht
  have := hc.1
  have := hc.2.1
  omega

/-! ## The three jobs -/

theorem in1 : y1.In mem where
  large := by decide
  words := chain_at (by decide +kernel)
  zero := holds (e := (0x2000400, 64, z 64)) (by decide +kernel)
  zeroAlign := by decide
  lin i hi := by
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    show UsizeAt mem (off 0x2001200#64 0) 0 ∧ X8At mem (off 0x2001200#64 64) zero8
    exact ⟨⟨by decide, sub (a := 0x2001200#64) (n := 256) (bs := z 256) (by decide +kernel) 0 _ (by decide +kernel) (by decide +kernel)⟩,
      x8_zero (sub (a := 0x2001200#64) (n := 256) (bs := z 256) (by decide +kernel) 64 _ (by decide +kernel) (by decide +kernel))⟩
  linAlign := by decide
  rights _ h := absurd h (Nat.not_lt_zero _)
  cols c h := by
    obtain rfl : c = 0 := Nat.lt_one_iff.1 h
    show KsAt mem 0x2001500#64 col
    exact ⟨by unfold NoWrap; decide, holds (e := (0x2001500, 128, col.flatMap K.toBytes)) (by decide +kernel)⟩
  colLen c h := by rw [List.mem_singleton.1 h]; decide
  colsPos := by decide
  colsFew := by decide
  usedLt c h := by rw [List.mem_singleton.1 h]; decide
  covers := ⟨fun t h ↦ by rw [List.mem_singleton.1 h]; exact List.mem_cons_self, fun _ h ↦ absurd h List.not_mem_nil⟩
  eqr := ⟨by unfold NoWrap; decide, holds (e := (0x2001000, 192, (List.replicate 8 (0 : E)).flatMap E.toBytes)) (by decide +kernel)⟩
  eqrLen := by decide
  const t h := by
    simp only [ExpandJob.tables, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact table_at (n := 32) addr_0 (by decide +kernel) (by decide +kernel)
    · exact table_at (n := 32) addr_1 (by decide +kernel) (by decide +kernel)
  idx := idx_at
  stateEnd := by unfold NoWrap; decide
  stateAlign := by decide
  slotsEnd := by unfold NoWrap; decide
  slotsAlign := by decide
  empty v hv := by
    have hv : v < 2 := hv
    interval_cases v
    · exact ProverAsm.Witness.TranscriptTier.wordAt8 (sub (a := 0x2002000#64) (n := 2560) (bs := w (2 ^ 64 - 1) ++ z 1272 ++ w (2 ^ 64 - 1) ++ z 1272) (by decide +kernel) 0 (w (2 ^ 64 - 1)) (by decide +kernel) (by decide +kernel))
    · exact ProverAsm.Witness.TranscriptTier.wordAt8 (sub (a := 0x2002000#64) (n := 2560) (bs := w (2 ^ 64 - 1) ++ z 1272 ++ w (2 ^ 64 - 1) ++ z 1272) (by decide +kernel) 1280 (w (2 ^ 64 - 1)) (by decide +kernel) (by decide +kernel))

theorem in2 : y2.In mem where
  large := by decide
  words := chain_at (by decide +kernel)
  state v h := by
    have h4 : v < 4 := h
    interval_cases v <;> exact x8_zero (sub (a := 0x2003000#64) (n := 768) (bs := z 768) (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel))
  stateEnd := by unfold NoWrap; decide
  stateAlign := by decide
  baseNe := by decide
  r := x8_zero (holds (e := (0x2004800, 192, z 192)) (by decide +kernel))
  rAlign := by decide
  eqr := ⟨by unfold NoWrap; decide, holds (e := (0x2004900, 192, (List.replicate 8 (0 : E)).flatMap E.toBytes)) (by decide +kernel)⟩
  eqrLen := by decide
  atOne := holds (e := (0x2004a00, 1, [0])) (by decide +kernel)
  const := table_at (n := 32) addr_2 (by decide +kernel) (by decide +kernel)
  idx := idx_at
  slotsEnd := by unfold NoWrap; decide
  slotsAlign := by decide
  empty v hv := by
    have hv : v < 2 := hv
    interval_cases v <;> exact sub (a := 0x2005000#64) (n := 1792) (bs := z 1792) (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)

theorem in3 : y3.In mem where
  words := chain_at (by decide +kernel)
  cols c h := by
    obtain rfl : c = 0 := Nat.lt_one_iff.1 h
    show KsAt mem 0x2001500#64 col
    exact ⟨by unfold NoWrap; decide, holds (e := (0x2001500, 128, col.flatMap K.toBytes)) (by decide +kernel)⟩
  colLen c h := by rw [List.mem_singleton.1 h]; decide
  point := ⟨by unfold NoWrap; decide, holds (e := (0x2006600, 96, (List.replicate 4 (0 : E)).flatMap E.toBytes)) (by decide +kernel)⟩
  pointLen := by decide
  const t h := by
    simp only [mleEvalTables, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact table_at (n := 16) addr_3 (by decide +kernel) (by decide +kernel)
    · exact table_at (n := 32) addr_4 (by decide +kernel) (by decide +kernel)
    · exact table_at (n := 16) addr_5 (by decide +kernel) (by decide +kernel)
    · exact table_at (n := 16) addr_6 (by decide +kernel) (by decide +kernel)
    · exact table_at (n := 24) addr_7 (by decide +kernel) (by decide +kernel)
  outEnd := by unfold NoWrap; decide

/-- What each job's claims read. -/
def o1 : List (BitVec 64 × Nat) :=
  y1.chain.regions ++ [(0x2000400, 64), (0x2001000, 192), (0x2001200, 256), (la 8, 16), (0x2001500, 128), (la 0, 32), (la 1, 32)]
def o2 : List (BitVec 64 × Nat) :=
  y2.chain.regions ++ [(0x2004800, 192), (0x2004900, 192), (0x2004a00, 1), (0x2003180, 384), (la 8, 16), (la 2, 32)]
def o3 : List (BitVec 64 × Nat) :=
  y3.chain.regions ++ [(0x2006600, 96), (0x2001500, 128), (la 3, 16), (la 4, 32), (la 5, 16), (la 6, 16), (la 7, 24)]

theorem label_eq {l : Label} {i : Nat} (h : addrOf l = la i) : (Kraken.label! l).toBitVec = la i := h

theorem objs1 : y1.objs = o1 := by
  simp only [ExpandJob.objs, workerIdx, tableRegions, ExpandJob.tables, List.map_cons, List.map_nil, addr_8, label_eq addr_0, label_eq addr_1]
  decide +kernel

theorem objs2 : y2.objs = o2 := by
  simp only [FoldJob.objs, workerIdx, tableRegions, FoldJob.table, List.map_cons, List.map_nil, addr_8, label_eq addr_2]
  decide +kernel

theorem objs3 : y3.objs = o3 := by
  simp only [EvalsJob.objs, tableRegions, mleEvalTables, List.map_cons, List.map_nil, label_eq addr_3, label_eq addr_4, label_eq addr_5, label_eq addr_6, label_eq addr_7]
  decide +kernel

theorem one_region {a : BitVec 64} {n o m : Nat} {q : BitVec 64} (h : InRange (off a o) m q) (ho : o + m ≤ n) (hn : n ≤ 2 ^ 64) : InRegions [(a, n)] q :=
  ⟨(a, n), List.mem_cons_self, by
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) h
    have e : q = off a o + BitVec.ofNat 64 (q - off a o).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [e, show off a o + _ = a + BitVec.ofNat 64 o + _ from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    have h' : (q - off a o).toNat < m := h
    exact inRange_ofNat (by omega) hn⟩

theorem places1 : Places 2 1 (InRegions (o1 ++ [(0x2002000, 2560)] ++ [(0x2003000, 384)])) y1.objs y1.slotV y1.own :=
  places_of objs1 (by decide +kernel) (fun w hw q hq ↦ by
    interval_cases w
    · exact one_region (a := 0x2002000) (o := 0) hq (by decide) (by decide)
    · exact one_region (a := 0x2002000) (o := 1280) hq (by decide) (by decide))
    (fun c hc q ⟨t, ht, v, hv, hq⟩ ↦ by
      obtain rfl := task_zero hc ht
      have hv : v ∈ [0, 1] := hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact one_region (a := 0x2003000) (o := 0) hq (by decide) (by decide)
      · exact one_region (a := 0x2003000) (o := 192) hq (by decide) (by decide)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem places2 : Places 2 1 (InRegions (o2 ++ [(0x2005000, 1792)] ++ [(0x2003000, 384)])) y2.objs y2.slotV y2.own :=
  places_of objs2 (by decide +kernel) (fun w hw q hq ↦ by
    interval_cases w
    · exact one_region (a := 0x2005000) (o := 0) hq (by decide) (by decide)
    · exact one_region (a := 0x2005000) (o := 896) hq (by decide) (by decide))
    (fun c hc q ⟨t, ht, v, hv, hq⟩ ↦ by
      obtain rfl := task_zero hc ht
      have hv : v ∈ [0, 1] := hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact one_region (a := 0x2003000) (o := 0) hq (by decide) (by decide)
      · exact one_region (a := 0x2003000) (o := 192) hq (by decide) (by decide)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem places3 (T : Nat) : Places T 1 (InRegions (o3 ++ [] ++ [(0x2006400, 24)])) y3.objs (fun _ _ ↦ False) y3.own :=
  places_of objs3 (by decide +kernel) (fun _ _ _ h ↦ h.elim)
    (fun c hc q ⟨t, ht, hq⟩ ↦ by
      obtain rfl := task_zero hc ht
      exact one_region (a := 0x2006400) (o := 0) hq (by decide) (by decide)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **The GOT slots are pairwise apart, and off regions** that end below the first slot's window or start at the jobs' data. -/
theorem got_clear {L : List (BitVec 64 × Nat)} (h : L.all (fun r ↦ r.1.toNat + r.2 ≤ 0x1024000 || (0x2000000 ≤ r.1.toNat && r.1.toNat + r.2 ≤ 2 ^ 64)) = true) :
    GotClear (InRegions L) := by
  have hc : ∀ l ∈ runtimeSyms, gotLabel l ∈ labels ∧ 0x1024000 ≤ idxAddr labels (gotLabel l) ∧ idxAddr labels (gotLabel l) + 8 ≤ 0x2000000 := by decide +kernel
  have e' : ∀ l ∈ runtimeSyms, (gotAddr l).toNat = idxAddr labels (gotLabel l) := fun l hl ↦ by
    obtain ⟨h1, -, h2⟩ := hc l hl
    rw [show gotAddr l = BitVec.ofNat 64 (idxAddr labels (gotLabel l)) from place_data bytes_ok count_ok own_ok apart_ok h1, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hp : runtimeSyms.Pairwise fun l l' ↦ idxAddr labels (gotLabel l) + 8 ≤ idxAddr labels (gotLabel l') ∨
      idxAddr labels (gotLabel l') + 8 ≤ idxAddr labels (gotLabel l) := by decide +kernel
  refine ⟨hp.imp_of_mem fun {l l'} hl hl' h ↦ by unfold Apart; rw [e' l hl, e' l' hl']; exact h, fun q ⟨r, hr, hq⟩ l hl i hi hin ↦ ?_⟩
  have hb := List.all_eq_true.1 h r hr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨-, h1, h2⟩ := hc l hl
  have hq' := (Sym.inRange_iff (by omega)).1 hq
  have e : (gotAddr l + BitVec.ofNat 64 i).toNat = idxAddr labels (gotLabel l) + i := by rw [Sym.toNat_add_ofNat _ _ (by rw [e' l hl]; omega), e' l hl]
  rw [BarFix.one hin] at e
  omega

theorem entered (rt : Runtime) (k : Nat) {data : BitVec 64} {n frame : Nat} (hn : n = 1) :
    Entered rt k { data, vtable := 0, entry := Host.addrOf (k + 0), tasks := 1 } data n frame (frame + max 40 rt.budget) (max 40 rt.budget) :=
  ⟨rfl, rfl, hn.symm, by omega, Nat.le_refl _, Nat.le_max_right _ _⟩

end

/-- **The premises of the three jobs hold together**, for every runtime: one host with the code, one memory `e`, two workers. -/
theorem jobs_sat (rt : Runtime) : ∃ (h : Host) (e : DataMem) (k : Fin 9 → Nat) (y1 : ExpandJob) (y2 : FoldJob) (y3 : EvalsJob) (S : Nat) (j1 j2 j3 : Job)
    (J1 J2 J3 : BitVec 64 → Prop), (∀ i : Fin 9, @NativeRustcX64.Placed h (fns.getD i fnA).code (k i)) ∧
      (40 ≤ S ∧ @Entered h rt (k 0) j1 y1.data (taskCount y1.blocks taskBlocks) expandFrame (expandFrame + S) S ∧ @ExpandJob.In (@instLabelsOfHost h) y1 e ∧
        @Places h y1.T j1.tasks J1 (@ExpandJob.objs (@instLabelsOfHost h) y1) y1.slotV y1.own ∧ y1.T = 2 ∧ j1.tasks = 1) ∧
      (@Entered h rt (k 2) j2 y2.data (taskCount y2.blocks foldBlocks) foldFrame (foldFrame + S) S ∧ @FoldJob.In (@instLabelsOfHost h) y2 e ∧
        @Places h y2.T j2.tasks J2 (@FoldJob.objs (@instLabelsOfHost h) y2) y2.slotV y2.own ∧ y2.T = 2 ∧ j2.tasks = 1) ∧
      (@Entered h rt (k 3) j3 y3.data y3.cols.length (evalsFrame + mleFrame) (evalsFrame + mleFrame + S) S ∧ @EvalsJob.In (@instLabelsOfHost h) y3 e ∧
        @Places h 2 j3.tasks J3 (@EvalsJob.objs (@instLabelsOfHost h) y3) (fun _ _ ↦ False) y3.own ∧
        @GotClear (@instLabelsOfHost h) J3 ∧ j3.tasks = 1) := by
  have hp : ∀ i : Fin 9, ∃ k, @NativeRustcX64.Placed host (fns.getD i fnA).code k := fun i ↦ by
    have hi : (i : Nat) < fns.length := i.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact place_placed bytes_ok count_ok own_ok apart_ok (List.getElem_mem hi)
  let k : Fin 9 → Nat := fun i ↦ (hp i).choose
  let job : Nat → BitVec 64 → Job := fun i d ↦ { data := d, vtable := 0, entry := @Host.addrOf host (i + 0), tasks := 1 }
  refine ⟨host, mem, k, y1, y2, y3, max 40 rt.budget, job (k 0) y1.data, job (k 2) y2.data, job (k 3) y3.data, _, _, _, fun i ↦ (hp i).choose_spec,
    ⟨Nat.le_max_left _ _, entered rt _ (by decide +kernel), in1, places1, rfl, rfl⟩, ⟨entered rt _ (by decide +kernel), in2, places2, rfl, rfl⟩,
    ⟨entered rt _ (by decide +kernel), in3, places3 2, got_clear (by decide +kernel), rfl⟩⟩

#guard_axioms jobs_sat

end

end ProverAsm.Bus.X64.Table.Sat
