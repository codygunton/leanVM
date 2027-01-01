module

public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Commit.X64.RunLayers.LiveWalks
public import ProverAsm.Commit.X64.RunLayers.WideRun
public import ProverAsm.Runtime.X64.CallRule
import all ProverX64V3Clmul.Ntt.GatheredRun.BlockWalks
import all ProverAsm.Commit.X64.RunLayers.WideWalks
import all ProverAsm.Commit.X64.RunLayers.LiveWalks
import ProverAsm.Heavy

/-!
# `run_layers` with a list of live rows: `RunLayersLive`

A sweep does one block for each run of the list's rows that are in one block (`chunk_by`). The list is in order, so the
blocks come in order, and a sweep skips only blocks with no live row (`RowsAt.skip`).

- `Rows p rs`: the list `rs` at `p`. `Rows.row`: a row as a walk reads it.
- `AtL`: in a sweep, with `b` blocks done and `rem` rows left from `cur`. `InRun j m`: a run of `m` rows from row `j`.
- `hd_run`, `in_run`, `rn_run`, `bk_run`: a run's first row, its next row, its call, and the return.
- `first_run`, `end_run`: the head and the end of a sweep. `sweep_live`: a sweep.
- `run_layers_live`: the contract for each value of `live`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Wide

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Model.Ntt
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.GatheredRun (apart_of regsOk leaf_reg add_ev sub_ev lt_ev eq_ev getD_at octL quadL
  loneL OctIn QuadIn LoneIn)
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers (code)

set_option Elab.async false

@[expose] public section

/-- The environment of a walk that reads the row at `x`. -/
def envL (m0 d : MachineData) (ret x : BitVec 64) : Env :=
  { Env.ofMachine d [(fw m0 0, 224), (fw m0 224, 56), (x, 8)] (ret := ret) with roRegions := [1, 2] }

namespace WCx

/-- The block of row `i` of the list, in the sweep from layer `L`. -/
def blkOf (X : WCx) (L : Nat) (rs : List Nat) (i : Nat) : Nat := rs.getD i 0 / 2 ^ (X.a.N - L)

/-- **The list of live rows** `rs` at `p`. -/
structure Rows (X : WCx) (p : BitVec 64) (rs : List Nat) : Prop where
  live : X.a.live = some (p, rs)
  ptr : BitVec.ofNat 64 (stackArg X.m0 5) = p
  nz : p ≠ 0
  cnt : stackArg X.m0 6 = rs.length
  word : ∀ i < rs.length, WordAt X.m0.dmem (p + BitVec.ofNat 64 (8 * i)) 8 (rs.getD i 0)
  sorted : ∀ i j, i ≤ j → j < rs.length → rs.getD i 0 ≤ rs.getD j 0
  lt : ∀ i < rs.length, rs.getD i 0 < 2 ^ (X.a.N - X.a.outer)
  off : OffStack X.m0 X.S p (8 * rs.length)
  apart : Apart p (8 * rs.length) X.a.bufPtr (8 * X.a.buf.length)

/-- **In a sweep of `r` layers from `L`** at directive `i`, with `b` blocks done and `rem` rows left from `cur`. -/
structure AtL [Host] (X : WCx) (k i r L b : Nat) (cur : BitVec 64) (rem : Nat) (o : Option (BitVec 64 × Nat))
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  rsp : rspOf st.data = fw X.m0 8
  ins : X.InW (X.blockW L r o) st.data
  r13 : reg st.data .r13 = fw X.m0 56
  r14 : reg st.data .r14 = BitVec.ofNat 64 X.a.N
  rbp : reg st.data .rbp = BitVec.ofNat 64 (X.a.N - L)
  cur : reg st.data (curR r) = cur
  rem : reg st.data (remR r) = BitVec.ofNat 64 rem
  rows : RowsAt X.D X.a (X.ip o) L b st.data.dmem
  src : o = none ∨ o = X.src
  lo : X.a.first ≤ L
  hi : L < X.a.N
  rad : rad X.a L = r

/-- **At the end of a sweep** of `r` layers from `L`: its blocks are done. -/
structure AtNd [Host] (X : WCx) (k r L : Nat) (o : Option (BitVec 64 × Nat)) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + endL r)
  rsp : rspOf st.data = fw X.m0 8
  ins : X.InW (X.blockW L r o) st.data
  r13 : reg st.data .r13 = fw X.m0 56
  r14 : reg st.data .r14 = BitVec.ofNat 64 X.a.N
  rows : RowsAt X.D X.a (X.ip o) L (2 ^ (L - X.a.outer)) st.data.dmem
  src : o = none ∨ o = X.src
  lo : X.a.first ≤ L
  hi : L < X.a.N
  rad : rad X.a L = r

/-- **A run of `m` rows from row `j`**: rows of one block. -/
structure InRun (X : WCx) (r L : Nat) (rs : List Nat) (j m : Nat) (d : MachineData) : Prop where
  pos : 0 < m
  le : j + m ≤ rs.length
  same : ∀ i < m, X.blkOf L rs (j + i) = X.blkOf L rs j
  rax : reg d .rax = BitVec.ofNat 64 (rs.getD j 0)
  len : reg d (lenR r) = BitVec.ofNat 64 m

/-- **At a run's next row.** -/
structure AtIn [Host] (X : WCx) (k r L : Nat) (p : BitVec 64) (rs : List Nat) (o : Option (BitVec 64 × Nat)) (j m : Nat)
    (st : MachineState) : Prop where
  at_ : X.AtL k (innL r) r L (X.blkOf L rs j) (p + BitVec.ofNat 64 (8 * j)) (rs.length - j) o st
  run : X.InRun r L rs j m st.data
  more : j + m < rs.length
  rcx : reg st.data .rcx = BitVec.ofNat 64 (rs.getD (j + m - 1) 0)

/-- **At a run's call**: the next row, if there is one, is of another block. -/
structure AtRn [Host] (X : WCx) (k r L : Nat) (p : BitVec 64) (rs : List Nat) (o : Option (BitVec 64 × Nat)) (j m : Nat)
    (st : MachineState) : Prop where
  at_ : X.AtL k (runL r) r L (X.blkOf L rs j) (p + BitVec.ofNat 64 (8 * j)) (rs.length - j) o st
  run : X.InRun r L rs j m st.data
  last : j + m < rs.length → X.blkOf L rs (j + m) ≠ X.blkOf L rs j

/-- **At the return of a run's call.** -/
structure AtBk [Host] (X : WCx) (k r L : Nat) (p : BitVec 64) (rs : List Nat) (o : Option (BitVec 64 × Nat)) (j m : Nat)
    (st : MachineState) : Prop where
  at_ : X.AtL k (bakL r) r L (X.blkOf L rs j + 1) (p + BitVec.ofNat 64 (8 * (j + m))) (rs.length - j) o st
  pos : 0 < m
  le : j + m ≤ rs.length
  same : ∀ i < m, X.blkOf L rs (j + i) = X.blkOf L rs j
  len : reg st.data (lenR r) = BitVec.ofNat 64 m
  last : j + m < rs.length → X.blkOf L rs (j + m) ≠ X.blkOf L rs j

end WCx

end

public section

/-! ## The values -/

/-- A row's block: `v >> n`. -/
theorem shr_ev {v n : Nat} (hn : n < 64) (hv : v < 2 ^ 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 v) (BitVec.ofNat 64 n) = BitVec.ofNat 64 (v / 2 ^ n) := by
  have key : ∀ n < 64, shiftCount .W64 (BitVec.ofNat 64 n) = n := by decide +kernel
  simp only [BinOp.apply, low_W64, ext_W64, key n hn]
  change BitVec.ofNat 64 v >>> n = _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hv,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv)]

/-- The address of a row. -/
theorem idx_ev (x : BitVec 64) (m : Nat) :
    BinOp.apply .add .W64 x (BinOp.apply .mul .W64 (BitVec.ofNat 64 m) (BitVec.ofNat 64 8)) =
      x + BitVec.ofNat 64 (8 * m) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

/-- The registers of the three copies. -/
theorem regs_saved {r : Nat} (hr : r = 1 ∨ r = 2 ∨ r = 3) :
    calleeSaved (curR r) = true ∧ calleeSaved (remR r) = true ∧ calleeSaved (lenR r) = true := by
  rcases hr with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

/-- The addresses above the frame. -/
theorem up_okL [Kraken.Labels] (m0 : MachineData) {env : Env} (h0 : env.base 0 = fw m0 0) (h1 : env.base 1 = fw m0 224)
    {l : List (Sym × Nat × Int)}
    (hl : AllOf (fun p : Sym × Nat × Int => p.1.eval env = env.base p.2.1 + BitVec.ofInt 64 p.2.2) l) :
    AllOf (fun p : Sym × Nat × Int => p.1.eval env = env.base p.2.1 + BitVec.ofInt 64 p.2.2) (upL ++ l) := by
  have e : ∀ o : Nat, env.base 0 + BitVec.ofInt 64 ((224 + o : Nat) : Int) =
      env.base 1 + BitVec.ofInt 64 (o : Int) := fun o => by
    rw [h0, h1, BitVec.ofInt_natCast, BitVec.ofInt_natCast, fw_base, fw_add]
  exact ⟨e 0, e 8, e 16, e 24, e 32, e 40, e 48, hl⟩

/-- An alias at the start of a region. -/
theorem at_start (x : BitVec 64) : x = x + BitVec.ofInt 64 0 := by
  rw [show BitVec.ofInt 64 0 = 0#64 from by decide, BitVec.add_zero]

namespace WCx

section
variable [Host] {X : WCx} {k N : Nat} {st : MachineState} {p : BitVec 64} {rs : List Nat}

/-! ## The list -/

/-- **The list of the call.** -/
theorem Ok.rowsOf (C : X.Ok N) (h : X.a.live = some (p, rs)) : X.Rows p rs := by
  have hp := C.pre.live
  rw [h] at hp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hp
  refine ⟨h, by rw [h1]; exact ProverX64V3Clmul.Trace.ofNat_toNat' _, h2, h3, fun i hi => ?_, fun i j hij hj => ?_,
    fun i hi => ?_, h7, h8⟩
  · rw [getD_at rs 0 hi]
    exact ProverAsm.Bus.X64.wordAt_of_usizeAt (h4 i hi)
  · rcases Nat.eq_or_lt_of_le hij with rfl | hij
    · exact Nat.le_refl _
    · rw [getD_at rs 0 hj, getD_at rs 0 (Nat.lt_trans hij hj)]
      exact List.pairwise_iff_getElem.mp h5 i j _ hj hij
  · rw [getD_at rs 0 hi]
    exact h6 _ (List.getElem_mem hi)

section
variable {L : Nat}

omit [Host] in
theorem Rows.len (R : X.Rows p rs) : rs.length < 2 ^ 64 := by
  have h := R.off.1
  unfold NoWrap at h
  omega

/-- **Row `i` of the list, as a walk reads it.** -/
theorem Rows.row (R : X.Rows p rs) (C : X.Ok N) {ws : List (Nat × BitVec 64)} {d : MachineData} (Q : X.InW ws d)
    {i : Nat} (hi : i < rs.length) {x : BitVec 64} (hx : x = p + BitVec.ofNat 64 (8 * i)) :
    WordAt d.dmem x 8 (rs.getD i 0) ∧ NoWrap x 8 ∧ Apart (fw X.m0 0) 224 x 8 ∧
      ∀ j < 8, X.Rd (x + BitVec.ofNat 64 j) := by
  subst hx
  have hr := C.room'
  have h1 := R.off.1
  have h2 := R.off.2
  unfold NoWrap at h1
  have e : (p + BitVec.ofNat 64 (8 * i)).toNat = p.toNat + 8 * i :=
    NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  have hin : ∀ j < 8, InRange p (8 * rs.length) (p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) := fun j hj =>
    in_part (u := 8 * i) (n := 8) (by omega) (inRange_ofLt hj)
  refine ⟨(R.word i hi).of_agree fun j hj => Q.same _ (C.off_own R.off R.apart (hin j hj)), ?_, ?_, fun j hj => ?_⟩
  · unfold NoWrap
    omega
  · have e0 := fw_toNat hr (o := 0) (by decide)
    have e1 := stk_toNat hr
    have h3 := hr.low
    have h4 := hr.frame
    unfold Apart at h2 ⊢
    omega
  · exact C.rdLive (p, rs) R.live _ (hin j hj)

omit [Host] in
/-- The blocks of the list are in order. -/
theorem Rows.blk_le (R : X.Rows p rs) {i j : Nat} (h : i ≤ j) (hj : j < rs.length) :
    X.blkOf L rs i ≤ X.blkOf L rs j := Nat.div_le_div_right (R.sorted i j h hj)

/-- A row's block is a block of the sweep. -/
theorem Rows.blk_lt (R : X.Rows p rs) (C : X.Ok N) (hlo : X.a.first ≤ L) (hhi : L < X.a.N) {i : Nat}
    (hi : i < rs.length) : X.blkOf L rs i < 2 ^ (L - X.a.outer) :=
  (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by
    rw [← rows_split (Nat.le_trans C.pre.layers.1 hlo) (Nat.le_of_lt hhi)]
    exact R.lt i hi)

omit [Host] in
/-- A sweep does the block of each row of the list. -/
theorem Rows.alive (R : X.Rows p rs) {i : Nat} (hi : i < rs.length) :
    Alive X.a L (X.blkOf L rs i * 2 ^ (X.a.N - L)) := by
  refine (alive_some R.live).mpr ⟨rs.getD i 0, ?_, (Nat.mul_div_cancel _ (Nat.two_pow_pos _)).symm⟩
  rw [getD_at rs 0 hi]
  exact List.getElem_mem hi

omit [Host] in
/-- A block that a sweep does is the block of a row of the list. -/
theorem Rows.of_alive (R : X.Rows p rs) {q : Nat} (h : Alive X.a L q) :
    ∃ i < rs.length, X.blkOf L rs i = q / 2 ^ (X.a.N - L) := by
  obtain ⟨v, hv, e⟩ := (alive_some R.live).mp h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  exact ⟨i, hi, by unfold blkOf; rw [getD_at rs 0 hi]; exact e⟩

end

/-! ## The walks -/

/-- The environment of a walk that reads a row is well formed. -/
theorem Ok.wfL (C : X.Ok N) {d : MachineData} {ret x : BitVec 64} (hk : Kept X.m0.dmem d.dmem) (hm : Mapped d.dmem x 8)
    (hn : NoWrap x 8) (ho : Apart (fw X.m0 0) 224 x 8) : (envL X.m0 d ret x).WFRo := by
  have w := C.wf (d := d) (ret := ret) hk
  have g0 : (envW X.m0 d ret).regions[0]? = some (fw X.m0 0, 224) := rfl
  have g1 : (envW X.m0 d ret).regions[1]? = some (fw X.m0 224, 56) := rfl
  refine Env.wf_of_ro ⟨⟨w.mapped 0 _ _ g0, w.noWrap 0 _ _ g0⟩, ⟨w.mapped 1 _ _ g1, w.noWrap 1 _ _ g1⟩, ⟨hm, hn⟩,
    trivial⟩ fun r r' y y' n n' hro hne e1 e2 => ?_
  have h4 : r < 3 := (List.getElem?_eq_some_iff.mp e1).1
  have h5 : r' < 3 := (List.getElem?_eq_some_iff.mp e2).1
  rcases (show r = 1 ∨ r = 2 ∨ (r = 0 ∧ r' = 1) ∨ (r = 0 ∧ r' = 2) by omega) with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd (by simp [envL]) hro
  · exact absurd (by simp [envL]) hro
  · cases e1
    cases e2
    exact w.disjointOf 0 1 _ _ _ _ (by simp [envW]) (by decide) g0 g1
  · cases e1
    cases e2
    exact ho

/-- **A walk that reads no row**, then a continuation for each of its leaves. -/
theorem Ok.walkH (C : X.Ok N) (hk : NativeRustcX64.Placed code k) {i : Nat} {S : SState} {lv : List Leaf}
    {ws : List (Nat × BitVec 64)} (Q : X.InW ws st.data) {ret : BitVec 64} (hw : run code jtL cutsL i S = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (envW X.m0 st.data ret) k) lv) (hpc : st.pc = Host.addrOf (k + i))
    (hm : Match (envW X.m0 st.data ret) S st.data) {P : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (envW X.m0 st.data ret) k st' → P st') lv) : X.Run P st :=
  toRunW (walk_thenAcc hk hw (C.wf Q.kept) hret C.rdW C.wrW hpc hm (allOf_done cont))

/-- **A walk that reads the row at `x`**, then a continuation for each of its leaves. -/
theorem Ok.walkR (C : X.Ok N) (hk : NativeRustcX64.Placed code k) {i : Nat} {S : SState} {lv : List Leaf}
    {x : BitVec 64}
    (hwf : (envL X.m0 st.data 0 x).WFRo) (hrd : ∀ j < 8, X.Rd (x + BitVec.ofNat 64 j))
    (hw : run code jtL cutsL i S = some lv) (hret : AllOf (fun lf => lf.stop.RetOk (envL X.m0 st.data 0 x) k) lv)
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match (envL X.m0 st.data 0 x) S st.data) {P : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (envL X.m0 st.data 0 x) k st' → P st') lv) : X.Run P st := by
  refine toRunW (walk_thenAcc hk hw hwf hret (fun r y n hb i hi => ?_) (fun r y n hb hro i hi => ?_) hpc hm
    (allOf_done cont))
  · rcases r with _ | _ | _ | r
    · cases hb
      exact C.rdW (d := st.data) (ret := 0) 0 _ _ rfl i hi
    · cases hb
      exact C.rdW (d := st.data) (ret := 0) 1 _ _ rfl i hi
    · cases hb
      exact hrd i hi
    · simp [envL, Env.ofMachine] at hb
  · rcases r with _ | _ | _ | r
    · cases hb
      exact C.wrW (d := st.data) (ret := 0) 0 _ _ rfl (by simp [envW]) i hi
    · exact absurd (by simp [envL]) hro
    · exact absurd (by simp [envL]) hro
    · simp [envL, Env.ofMachine] at hb

omit [Host] in
/-- The state of a walk that reads no row. -/
theorem matH [Kraken.Labels] {d : MachineData} {ret : BitVec 64} (hsp : rspOf d = fw X.m0 8)
    (h13 : reg d .r13 = fw X.m0 56) : Match (envW X.m0 d ret) sH d :=
  match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨hsp.trans (fw_base X.m0 8).symm, h13.trans (fw_base X.m0 56).symm, trivial⟩
    trivial trivial (up_okL X.m0 rfl rfl (l := []) trivial)

omit [Host] in
/-- The state of a walk that reads the row at `x`, the value of `a`. -/
theorem matL [Kraken.Labels] {d : MachineData} {x : BitVec 64} {a : Sym} (hsp : rspOf d = fw X.m0 8)
    (h13 : reg d .r13 = fw X.m0 56) (hx : a.eval (envL X.m0 d 0 x) = x) :
    Match (envL X.m0 d 0 x) (initRo [1, 2] [224, 56, 8] [(.rsp, .ptr 0 8), (.r13, .ptr 0 56)] [] []
      (upL ++ [(a, 2, 0)])) d :=
  match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩
    ⟨hsp.trans (fw_base X.m0 8).symm, h13.trans (fw_base X.m0 56).symm, trivial⟩ trivial trivial
    (up_okL X.m0 rfl rfl ⟨hx.trans (at_start x), trivial⟩)

/-! ## A run -/

section
variable {r L b rem i i' : Nat} {cur : BitVec 64} {o : Option (BitVec 64 × Nat)}

/-- **A leaf that writes nothing**: the state of the sweep holds. -/
theorem AtL.leaf (O : X.AtL k i r L b cur rem o st) (C : X.Ok N) {x : BitVec 64} (hwf : (envL X.m0 st.data 0 x).WFRo)
    {S : SState} {s : MachineState} (hm : Match (envL X.m0 st.data 0 x) S s.data) (ok : frameOk [] S = true)
    (hr : regsOk (keepRs r) S = true) (hpc : s.pc = Host.addrOf (k + i')) : X.AtL k i' r L b cur rem o s := by
  obtain ⟨I, hs⟩ := O.ins.leaf C hwf rfl rfl rfl hm ok rfl .nil (fun _ h => h) (blockW_off X L r o)
  rw [List.nil_append] at I
  exact ⟨hpc, leaf_sp rfl hm (o := 8) (of_decide_eq_true (List.all_eq_true.mp hr _ List.mem_cons_self)), I,
    (leaf_reg hm hr 1 rfl).trans (fw_base X.m0 56), (leaf_reg hm hr 2 rfl).trans O.r14,
    (leaf_reg hm hr 3 rfl).trans O.rbp, (leaf_reg hm hr 4 rfl).trans O.cur, (leaf_reg hm hr 5 rfl).trans O.rem,
    C.rows O.src O.rows hs, O.src, O.lo, O.hi, O.rad⟩

/-- The row that a walk reads. -/
theorem load2 {d : MachineData} {x : BitVec 64} {v : Nat} (h : WordAt d.dmem x 8 v) :
    (envL X.m0 d 0 x).load 2 0 8 = BitVec.ofNat 64 v :=
  load_at (x := x) rfl (by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (ProverX64V3Clmul.Trace.lt_of_wordAt h)]
    exact h)

/-- **A run's first row.** -/
theorem hd_run (C : X.Ok N) (R : X.Rows p rs) (hk : NativeRustcX64.Placed code k) (hr : r = 1 ∨ r = 2 ∨ r = 3) {j : Nat}
    (hj : j < rs.length)
    (O : X.AtL k (headL r) r L (X.blkOf L rs j) (p + BitVec.ofNat 64 (8 * j)) (rs.length - j) o st) :
    X.Run (fun s => X.AtRn k r L p rs o j 1 s ∨ X.AtIn k r L p rs o j 1 s) st := by
  obtain ⟨S0, S1, hw, ⟨ok0, hk0, hv0⟩, ok1, hk1, hv1⟩ := hd_walk hr
  obtain ⟨w1, w2, w3, w4⟩ := R.row C O.ins hj rfl
  have hwf := C.wfL (ret := 0) O.ins.kept w1.1 w2 w3
  have hn := R.len
  have hc : (cOne r).eval (envL X.m0 st.data 0 (p + BitVec.ofNat 64 (8 * j))) = true ↔ rs.length - j = 1 :=
    eq_ev (a := .reg (remR r)) (b := .lit 1) (n := 1) O.rem rfl (by omega) (by decide)
  have hl := load2 (X := X) w1
  have hsame : ∀ i < 1, X.blkOf L rs (j + i) = X.blkOf L rs j := fun i hi => by
    obtain rfl : i = 0 := by omega
    rfl
  refine C.walkR hk hwf w4 hw ⟨trivial, trivial, trivial⟩ O.pc (matL O.rsp O.r13 O.cur)
    ⟨fun s hs => .inl ?_, fun s hs => .inr ?_, trivial⟩
  · have e := hc.mp hs.2.1.1
    exact ⟨O.leaf C hwf hs.1 ok0 hk0 hs.2.2, ⟨Nat.one_pos, by omega, hsame, (leaf_reg hs.1 hv0 0 rfl).trans hl,
      leaf_reg hs.1 hv0 1 rfl⟩, fun h => absurd h (by omega)⟩
  · have e := ne_of_false hc hs.2.1.1
    exact ⟨O.leaf C hwf hs.1 ok1 hk1 hs.2.2, ⟨Nat.one_pos, by omega, hsame, (leaf_reg hs.1 hv1 0 rfl).trans hl,
      leaf_reg hs.1 hv1 1 rfl⟩, by omega, (leaf_reg hs.1 hv1 2 rfl).trans hl⟩

/-- **A run's next row**: the run ends before it, or it is of the run. -/
theorem in_run (C : X.Ok N) (R : X.Rows p rs) (hk : NativeRustcX64.Placed code k) (hr : r = 1 ∨ r = 2 ∨ r = 3)
    {j m : Nat} (O : X.AtIn k r L p rs o j m st) :
    X.Run (fun s => (∃ m', X.AtRn k r L p rs o j m' s) ∨ X.AtIn k r L p rs o j (m + 1) s) st := by
  obtain ⟨S0, S1, S2, S3, hw, ⟨ok1, hk1, hv1⟩, ⟨ok2, hk2, hv2⟩, ok3, hk3, hv3⟩ := in_walk hr
  have A := O.at_
  have T := O.run
  have hmore := O.more
  have hpos := T.pos
  obtain ⟨w1, w2, w3, w4⟩ := R.row C A.ins hmore rfl
  have hwf := C.wfL (ret := 0) A.ins.kept w1.1 w2 w3
  have hn := R.len
  have hN : X.a.N - L < 64 := by
    have h := C.pre.layers
    omega
  have hv : ∀ i < rs.length, rs.getD i 0 < 2 ^ 64 := fun i hi =>
    ProverX64V3Clmul.Trace.lt_of_wordAt (R.word i hi)
  have hb : ∀ i < rs.length, X.blkOf L rs i < 2 ^ 64 := fun i hi =>
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hv i hi)
  have hl := load2 (X := X) w1
  have hne : cOther.eval (envL X.m0 st.data 0 (p + BitVec.ofNat 64 (8 * (j + m)))) = true ↔
      ¬ X.blkOf L rs (j + m - 1) = X.blkOf L rs (j + m) := by
    refine neg_ev (eq_ev ?_ ?_ (hb _ (by omega)) (hb _ hmore))
    · show BinOp.apply .shr .W64 (reg st.data .rcx) (reg st.data .rbp) = _
      rw [O.rcx, A.rbp]
      exact shr_ev hN (hv _ (by omega))
    · show BinOp.apply .shr .W64 ((envL X.m0 st.data 0 (p + BitVec.ofNat 64 (8 * (j + m)))).load 2 0 8)
        (reg st.data .rbp) = _
      rw [hl, A.rbp]
      exact shr_ev hN (hv _ hmore)
  have hrow : (cRow r).eval (envL X.m0 st.data 0 (p + BitVec.ofNat 64 (8 * (j + m)))) = true ↔
      ¬ rs.length - j = m + 1 :=
    neg_ev (eq_ev (a := .reg (remR r)) (b := .bin .add .W64 (.reg (lenR r)) (.lit 1)) A.rem
      (add_ev (a := .reg (lenR r)) (b := .lit 1) T.len rfl) (by omega) (by omega))
  -- the run's last row
  have hprev : X.blkOf L rs (j + m - 1) = X.blkOf L rs j := by
    have h := T.same (m - 1) (by omega)
    rwa [← Nat.add_sub_assoc hpos] at h
  have hnext : cOther.eval (envL X.m0 st.data 0 (p + BitVec.ofNat 64 (8 * (j + m)))) = false →
      ∀ i < m + 1, X.blkOf L rs (j + i) = X.blkOf L rs j := fun h i hi => by
    rcases Nat.lt_or_ge i m with h' | h'
    · exact T.same i h'
    · obtain rfl : i = m := by omega
      exact (Decidable.byContradiction (ne_of_false hne h)).symm.trans hprev
  refine C.walkR hk hwf w4 hw ⟨trivial, trivial, trivial, trivial, trivial⟩ A.pc
    (matL (a := nxtW r) A.rsp A.r13 ?_) ⟨fun s hs => ?_, fun s hs => .inl ⟨m, ?_⟩, fun s hs => .inr ?_,
      fun s hs => .inl ⟨m + 1, ?_⟩, trivial⟩
  · show BinOp.apply .add .W64 (reg st.data (curR r)) (BinOp.apply .mul .W64 (reg st.data (lenR r))
      (BitVec.ofNat 64 8)) = _
    rw [A.cur, T.len, idx_ev, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
  · -- a run is no longer than the list
    exfalso
    have h1 : (SBool.not (.cmp .ult .W64 (.reg (lenR r)) (.reg (remR r)))).eval
        (envL X.m0 st.data 0 (p + BitVec.ofNat 64 (8 * (j + m)))) = true :=
      ((Bool.and_eq_true _ _).mp (show (SBool.eval _ (.not (.cmp .ult .W64 (.reg (lenR r)) (.reg (remR r)))) &&
        SBool.eval _ (.not (.cmp .eq .W64 (.reg (lenR r)) (.reg (remR r))))) = true from hs.2.1.1)).1
    have h2 := (lt_ev (env := envL X.m0 st.data 0 (p + BitVec.ofNat 64 (8 * (j + m)))) (a := .reg (lenR r))
      (b := .reg (remR r)) T.len A.rem (by omega) (by omega)).mp h1
    omega
  · have h := hne.mp hs.2.1.2.1
    exact ⟨A.leaf C hwf hs.1 ok1 hk1 hs.2.2, ⟨hpos, T.le, T.same, (leaf_reg hs.1 hv1 0 rfl).trans T.rax,
      (leaf_reg hs.1 hv1 1 rfl).trans T.len⟩, fun _ h' => h (hprev.trans h'.symm)⟩
  · have h := hrow.mp hs.2.1.1
    exact ⟨A.leaf C hwf hs.1 ok2 hk2 hs.2.2, ⟨Nat.succ_pos m, by omega, hnext hs.2.1.2.1,
      (leaf_reg hs.1 hv2 0 rfl).trans T.rax, (leaf_reg hs.1 hv2 1 rfl).trans
        (add_ev (a := .reg (lenR r)) (b := .lit 1) T.len rfl)⟩, by omega, (leaf_reg hs.1 hv2 2 rfl).trans hl⟩
  · have h := Decidable.byContradiction (ne_of_false hrow hs.2.1.1)
    exact ⟨A.leaf C hwf hs.1 ok3 hk3 hs.2.2, ⟨Nat.succ_pos m, by omega, hnext hs.2.1.2.1,
      (leaf_reg hs.1 hv3 0 rfl).trans T.rax, (leaf_reg hs.1 hv3 1 rfl).trans (A.rem.trans (by rw [h]))⟩,
      fun h' => absurd h' (by omega)⟩

/-- **The rows of a run**, from its next row. -/
theorem ins_run (C : X.Ok N) (R : X.Rows p rs) (hk : NativeRustcX64.Placed code k) (hr : r = 1 ∨ r = 2 ∨ r = 3)
    {j : Nat} : ∀ (n m : Nat) (st : MachineState), rs.length ≤ j + m + n → X.AtIn k r L p rs o j m st →
      X.Run (fun s => ∃ m', X.AtRn k r L p rs o j m' s) st
  | 0, _, _, hn, O => absurd O.more (Nat.not_lt.mpr hn)
  | n + 1, m, _, hn, O => (in_run C R hk hr O).bindR fun s h =>
    h.elim (fun h => .done _ h) fun h => ins_run C R hk hr n (m + 1) s (by omega) h

omit [Host] in
theorem leafL_eq (hr : r = 1 ∨ r = 2 ∨ r = 3) : leafL r = leafW r := by
  rcases hr with rfl | rfl | rfl <;> rfl

/-- **A run's call**, back at its return: the run's block is done. -/
theorem rn_run (C : X.Ok N) (R : X.Rows p rs) (hk : NativeRustcX64.Placed code k) (hB : X.Call r)
    (hr : r = 1 ∨ r = 2 ∨ r = 3) {j m : Nat} (O : X.AtRn k r L p rs o j m st) :
    X.Run (X.AtBk k r L p rs o j m) st := by
  obtain ⟨S, hw, ok, hrs⟩ := rn_walk hr
  obtain ⟨c1, c2, c3⟩ := regs_saved hr
  have A := O.at_
  have T := O.run
  have hpos := T.pos
  have hle := T.le
  have hj : j < rs.length := by omega
  have hN : X.a.N - L < 64 := by
    have h := C.pre.layers
    omega
  have Q := A.ins
  let ret := (Host.addrOf (k + bakL r)).toBitVec
  refine Eventually.bindR (C.walkH hk Q (ret := ret) hw ⟨rfl, trivial⟩ A.pc (matH A.rsp A.r13) (P := fun s =>
      Match (envW X.m0 st.data ret) S s.data ∧ s.pc = Kraken.Labels.label! (leafL r) ∧
        retOf s.data = Host.addrOf (k + bakL r)) ⟨fun s hs => ⟨hs.1, hs.2.2.1, hs.2.2.2⟩, trivial⟩)
    fun s ⟨hm, hpc, hret⟩ => ?_
  obtain ⟨I, hs'⟩ := Q.leaf C (C.wf Q.kept) rfl rfl rfl hm ok rfl .nil (fun _ h => h) (blockW_off X L r o)
  rw [List.nil_append] at I
  have hsp : rspOf s.data = fw X.m0 0 :=
    leaf_sp rfl hm (o := 0) (of_decide_eq_true (List.all_eq_true.mp hrs _ List.mem_cons_self))
  have F : X.Sweep r L (X.blkOf L rs j) := ⟨A.lo, A.hi, A.rad, R.blk_lt C A.lo A.hi hj, R.alive hj⟩
  have hsi : reg s.data .rsi = BitVec.ofNat 64 (X.blkOf L rs j) := by
    refine (leaf_reg hm hrs 8 rfl).trans ?_
    show BinOp.apply .shr .W64 (reg st.data .rax) (reg st.data .rbp) = _
    rw [T.rax, A.rbp]
    exact shr_ev hN (ProverX64V3Clmul.Trace.lt_of_wordAt (R.word j hj))
  have hcur : reg s.data (curR r) = p + BitVec.ofNat 64 (8 * (j + m)) := by
    refine (leaf_reg hm hrs 4 rfl).trans ?_
    show BinOp.apply .add .W64 (reg st.data (curR r)) (BinOp.apply .mul .W64 (reg st.data (lenR r))
      (BitVec.ofNat 64 8)) = _
    rw [A.cur, T.len, idx_ev, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
  refine Eventually.monoR (hB L _ o s F A.src I (C.rows A.src A.rows hs') (by rw [hpc, leafL_eq hr]) hsp
    ((leaf_reg hm hrs 7 rfl).trans (ptr_ev st.data ret 56)) hsi) fun s' h =>
      let ⟨p1, p2, p3, p4, p5⟩ := h
    ?_
  refine ⟨⟨p1.trans hret, ?_, p3, (p5 .r13 rfl).trans ((leaf_reg hm hrs 1 rfl).trans (ptr_ev st.data ret 56)),
    (p5 .r14 rfl).trans ((leaf_reg hm hrs 2 rfl).trans A.r14),
    (p5 .rbp rfl).trans ((leaf_reg hm hrs 3 rfl).trans A.rbp), (p5 _ c1).trans hcur,
    (p5 _ c2).trans ((leaf_reg hm hrs 5 rfl).trans A.rem), p4, A.src, A.lo, A.hi, A.rad⟩, hpos, hle, T.same,
    (p5 _ c3).trans ((leaf_reg hm hrs 6 rfl).trans T.len), O.last⟩
  rw [p2, hsp]
  exact fw_add X.m0 0 8

/-- **After a run**: the sweep's end, or the next run. -/
theorem bk_run (C : X.Ok N) (R : X.Rows p rs) (hk : NativeRustcX64.Placed code k) (hr : r = 1 ∨ r = 2 ∨ r = 3)
    {j m : Nat} (O : X.AtBk k r L p rs o j m st) :
    X.Run (fun s => X.AtNd k r L o s ∨ j + m < rs.length ∧
      X.AtL k (headL r) r L (X.blkOf L rs (j + m)) (p + BitVec.ofNat 64 (8 * (j + m))) (rs.length - (j + m)) o s)
      st := by
  obtain ⟨S0, S1, hw, ⟨ok0, hr0⟩, ok1, hr1⟩ := bk_walk hr
  have A := O.at_
  have hpos := O.pos
  have hle := O.le
  have hn := R.len
  have Q := A.ins
  have hc : (cLast r).eval (envW X.m0 st.data 0) = true ↔ rs.length - j = m :=
    eq_ev (a := .reg (remR r)) (b := .reg (lenR r)) A.rem O.len (by omega) (by omega)
  -- the rows up to the run's end are of the blocks that are done
  have hdone : ∀ i < j + m, X.blkOf L rs i < X.blkOf L rs j + 1 := fun i hi => by
    have h1 := R.blk_le (L := L) (show i ≤ j + m - 1 by omega) (by omega)
    have h2 : X.blkOf L rs (j + m - 1) = X.blkOf L rs j := by
      have h := O.same (m - 1) (by omega)
      rwa [← Nat.add_sub_assoc hpos] at h
    omega
  refine C.walkH hk Q (ret := 0) hw ⟨trivial, trivial, trivial⟩ A.pc (matH A.rsp A.r13)
    ⟨fun s hs => .inl ?_, fun s hs => .inr ?_, trivial⟩
  · have e := hc.mp hs.2.1.1
    obtain ⟨I, hs'⟩ := Q.leaf C (C.wf Q.kept) rfl rfl rfl hs.1 ok0 rfl .nil (fun _ h => h) (blockW_off X L r o)
    rw [List.nil_append] at I
    refine ⟨hs.2.2, leaf_sp rfl hs.1 (o := 8) (of_decide_eq_true (List.all_eq_true.mp hr0 _ List.mem_cons_self)), I,
      (leaf_reg hs.1 hr0 1 rfl).trans (ptr_ev st.data 0 56), (leaf_reg hs.1 hr0 2 rfl).trans A.r14,
      (C.rows A.src A.rows hs').skip (R.blk_lt C A.lo A.hi (by omega)) fun q hq _ => ?_, A.src, A.lo, A.hi, A.rad⟩
    obtain ⟨i, hi, e'⟩ := R.of_alive hq
    rw [← e']
    exact hdone i (by omega)
  · have e := ne_of_false hc hs.2.1.1
    have hlt : j + m < rs.length := by omega
    obtain ⟨I, hs'⟩ := Q.leaf C (C.wf Q.kept) rfl rfl rfl hs.1 ok1 rfl .nil (fun _ h => h) (blockW_off X L r o)
    rw [List.nil_append] at I
    have hb := R.blk_le (L := L) (Nat.le_add_right j m) hlt
    have hne := O.last hlt
    refine ⟨hlt, hs.2.2, leaf_sp rfl hs.1 (o := 8) (of_decide_eq_true (List.all_eq_true.mp hr1 _ List.mem_cons_self)),
      I, (leaf_reg hs.1 hr1 1 rfl).trans (ptr_ev st.data 0 56), (leaf_reg hs.1 hr1 2 rfl).trans A.r14,
      (leaf_reg hs.1 hr1 3 rfl).trans A.rbp, (leaf_reg hs.1 hr1 4 rfl).trans A.cur, ?_,
      (C.rows A.src A.rows hs').skip (by omega) fun q hq hq' => ?_, A.src, A.lo, A.hi, A.rad⟩
    · refine (leaf_reg hs.1 hr1 5 rfl).trans ?_
      rw [sub_ev (env := envW X.m0 st.data 0) (a := .reg (remR r)) (b := .reg (lenR r)) A.rem O.len (by omega),
        Nat.sub_sub]
    · obtain ⟨i, hi, e'⟩ := R.of_alive hq
      rw [← e'] at hq' ⊢
      refine hdone i (Nat.lt_of_not_le fun h => ?_)
      exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (R.blk_le (L := L) h hi) hq')

/-- **The runs of a sweep**, from row `j`. -/
theorem runs_run (C : X.Ok N) (R : X.Rows p rs) (hk : NativeRustcX64.Placed code k) (hB : X.Call r)
    (hr : r = 1 ∨ r = 2 ∨ r = 3) : ∀ (n j : Nat) (st : MachineState), rs.length ≤ j + n → j < rs.length →
      X.AtL k (headL r) r L (X.blkOf L rs j) (p + BitVec.ofNat 64 (8 * j)) (rs.length - j) o st →
      X.Run (X.AtNd k r L o) st
  | 0, _, _, hn, hj, _ => absurd hj (Nat.not_lt.mpr hn)
  | n + 1, j, _, hn, hj, O => by
    refine (hd_run C R hk hr hj O).bindR fun s1 h1 => ?_
    have h2 : X.Run (fun s => ∃ m, X.AtRn k r L p rs o j m s) s1 :=
      h1.elim (fun h => .done _ ⟨1, h⟩) fun h => ins_run C R hk hr rs.length 1 s1 (by omega) h
    refine h2.bindR fun s2 ⟨m, h3⟩ => (rn_run C R hk hB hr h3).bindR fun s3 h4 => ?_
    refine (bk_run C R hk hr h4).bindR fun s4 h5 => ?_
    rcases h5 with h5 | ⟨hlt, h5⟩
    · exact .done _ h5
    · have hpos := h4.pos
      exact runs_run C R hk hB hr n (j + m) s4 (by omega) hlt h5

/-- **The end of a sweep.** -/
theorem end_run (C : X.Ok N) (hk : NativeRustcX64.Placed code k) (hr : r = 1 ∨ r = 2 ∨ r = 3) (O : X.AtNd k r L o st) :
    X.Run (fun s => X.AtEnd k s ∨ X.AtSweep k (L + r) none s) st := by
  obtain ⟨S0, S1, hw, ⟨ok0, hr0⟩, ok1, hr1⟩ := en_walk hr
  obtain ⟨l1, l2, l3, l4, -⟩ := C.pre.layers
  have Q := O.ins
  have hhi := O.hi
  have he : (cEndW r).eval (envW X.m0 st.data 0) = true ↔ X.a.N ≤ L + r :=
    lt_ev (next_ev Q (runW_blockW (by simp [runW])) r) (b := .reg .r14) O.r14 (by omega) (by omega)
  refine C.walkH hk Q (ret := 0) hw ⟨trivial, trivial, trivial⟩ O.pc (matH O.rsp O.r13)
    ⟨fun s hs => .inl ?_, fun s hs => .inr ?_, trivial⟩
  · exact sweep_end C Q O.src O.lo hhi O.rad O.rows hs.1 ok0 hr0 (he.mp hs.2.1.1) hs.2.2
  · exact sweep_more C Q O.src O.lo O.rad O.rows O.r14 hs.1 ok1 hr1 (Nat.lt_of_not_le (ne_of_false he hs.2.1.1)) hs.2.2

/-- **The head of a sweep**: its first run, or its end if the list is empty. -/
theorem first_run (C : X.Ok N) (R : X.Rows p rs) (hk : NativeRustcX64.Placed code k) (O : X.AtSweep k L o st) :
    X.Run (fun s => X.AtNd k (rad X.a L) L o s ∨ 0 < rs.length ∧
      X.AtL k (headL (rad X.a L)) (rad X.a L) L (X.blkOf L rs 0) (p + BitVec.ofNat 64 (8 * 0)) (rs.length - 0) o s)
      st := by
  obtain ⟨A0, A1, A2, B0, B1, B2, C0, C1, C2, hw, hA, hB, hC⟩ := wS_run
  simp only [firstOk, Bool.and_eq_true] at hA hB hC
  obtain ⟨l1, l2, l3, l4, -⟩ := C.pre.layers
  have Q := O.ins
  have hlo := O.lo
  have hhi := O.hi
  have hn := R.len
  have hr := rad_cases (X := X) hhi
  have hrle : rad X.a L ≤ X.a.N - L := radixLayers_le _
  have hleft : leftW.eval (envW X.m0 st.data 0) = BitVec.ofNat 64 (X.a.N - L) :=
    leftW_ev O.r14 O.rbp (Nat.le_of_lt hhi)
  have hrad : radW.eval (envW X.m0 st.data 0) = BitVec.ofNat 64 (rad X.a L) := radW_ev hleft (by omega)
  have hc2 : cTwoW.eval (envW X.m0 st.data 0) = true ↔ rad X.a L = 2 :=
    eq_ev hrad (b := .lit 2) (n := 2) rfl (by omega) (by decide)
  have hc3 : cNot3W.eval (envW X.m0 st.data 0) = true ↔ ¬ rad X.a L = 3 :=
    neg_ev (eq_ev hrad (b := .lit 3) (n := 3) rfl (by omega) (by decide))
  have hptr : (envW X.m0 st.data 0).load 1 40 8 = p :=
    (load1 Q.words (v := BitVec.ofNat 64 (stackArg X.m0 5)) (base_run (by simp [baseW]))).trans R.ptr
  have hcnt : (envW X.m0 st.data 0).load 1 48 8 = BitVec.ofNat 64 rs.length :=
    (load1 Q.words (v := BitVec.ofNat 64 (stackArg X.m0 6)) (base_run (by simp [baseW]))).trans (by rw [R.cnt])
  have hnl : ¬ cNoList.eval (envW X.m0 st.data 0) = true := fun h => R.nz (by
    have h' : (low .W64 ((envW X.m0 st.data 0).load 1 40 8) == low .W64 (BitVec.ofNat 64 0)) = true := h
    rw [low_W64, low_W64, beq_iff_eq, hptr] at h'
    exact h')
  have hce : cEmpty.eval (envW X.m0 st.data 0) = true ↔ rs.length = 0 :=
    eq_ev (a := .load 1 48 8) (b := .lit 0) (n := 0) hcnt rfl hn (by decide)
  -- the words and the rows at a leaf, for the number of the sweep's layers
  have fin : ∀ (r : Nat) (S : SState) (s : MachineState), rad X.a L = r → Match (envW X.m0 st.data 0) S s.data →
      frameOk (headWs r ++ capS r) S = true →
      X.InW (X.blockW L r o) s.data ∧ RowsAt X.D X.a (X.ip o) L 0 s.data.dmem := fun r S s er hm ok => by
    subst er
    have hf : inFrame ((headWs (rad X.a L) ++ capS (rad X.a L)).map Prod.fst) = true := by
      rcases hr with h | h | h <;> rw [h] <;> rfl
    have ho : ((X.runW L o).map Prod.fst).all (offSlots ((headWs (rad X.a L) ++ capS (rad X.a L)).map Prod.fst)) =
        true := by
      rcases hr with h | h | h <;> rw [h] <;> cases o <;> rfl
    obtain ⟨I, hs'⟩ := Q.leaf C (C.wf Q.kept) rfl rfl rfl hm ok hf
      (sweep_vals C Q.words hlo (by omega) O.rbp O.rbx hleft (by omega) hr hrle) (fun _ h => h) ho
    exact ⟨I, C.rows O.src O.rows hs'⟩
  have empty : ∀ (r : Nat) (S : SState) (s : MachineState), rad X.a L = r → Match (envW X.m0 st.data 0) S s.data →
      frameOk (headWs r ++ capS r) S = true → regsOk endRs S = true → cEmpty.eval (envW X.m0 st.data 0) = true →
      s.pc = Host.addrOf (k + endL r) → X.AtNd k r L o s := fun r S s er hm ok hrs he hpc => by
    obtain ⟨I, R0⟩ := fin r S s er hm ok
    refine ⟨hpc, leaf_sp rfl hm (o := 8) (of_decide_eq_true (List.all_eq_true.mp hrs _ List.mem_cons_self)), I,
      (leaf_reg hm hrs 1 rfl).trans (ptr_ev st.data 0 56), (leaf_reg hm hrs 2 rfl).trans O.r14,
      R0.skip (Nat.zero_le _) fun q hq _ => ?_, O.src, hlo, hhi, er⟩
    obtain ⟨i, hi, -⟩ := R.of_alive hq
    exact absurd hi (by rw [hce.mp he]; exact Nat.not_lt_zero _)
  have first : ∀ (r : Nat) (S : SState) (s : MachineState), rad X.a L = r → Match (envW X.m0 st.data 0) S s.data →
      frameOk (headWs r ++ capS r) S = true → regsOk (firstRs r) S = true →
      cEmpty.eval (envW X.m0 st.data 0) = false → s.pc = Host.addrOf (k + headL r) → 0 < rs.length ∧
        X.AtL k (headL r) r L (X.blkOf L rs 0) (p + BitVec.ofNat 64 (8 * 0)) (rs.length - 0) o s :=
    fun r S s er hm ok hrs he hpc => by
    obtain ⟨I, R0⟩ := fin r S s er hm ok
    refine ⟨Nat.pos_of_ne_zero (ne_of_false hce he), hpc,
      leaf_sp rfl hm (o := 8) (of_decide_eq_true (List.all_eq_true.mp hrs _ List.mem_cons_self)), I,
      (leaf_reg hm hrs 1 rfl).trans (ptr_ev st.data 0 56), (leaf_reg hm hrs 2 rfl).trans O.r14,
      (leaf_reg hm hrs 3 rfl).trans (cntW_ev hleft (by omega)),
      ((leaf_reg hm hrs 4 rfl).trans hptr).trans (BitVec.add_zero p).symm, (leaf_reg hm hrs 5 rfl).trans hcnt,
      R0.skip (Nat.zero_le _) fun q hq hq' => ?_, O.src, hlo, hhi, er⟩
    obtain ⟨i, hi, e'⟩ := R.of_alive hq
    rw [← e'] at hq'
    exact absurd (R.blk_le (L := L) (Nat.zero_le i) hi) (Nat.not_le.mpr hq')
  refine C.walkH hk Q (ret := 0) hw
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ O.pc (matH O.rsp O.r13)
    ⟨fun s hs => absurd hs.2.1.1 hnl, fun s hs => ?_, fun s hs => ?_, fun s hs => absurd hs.2.1.1 hnl, fun s hs => ?_,
      fun s hs => ?_, fun s hs => absurd hs.2.1.1 hnl, fun s hs => ?_, fun s hs => ?_, trivial⟩
  · have er := hc2.mp hs.2.1.2.2.1
    rw [er]
    exact .inl (empty 2 A1 s er hs.1 hA.1.2.1 hA.1.2.2 hs.2.1.1 hs.2.2)
  · have er := hc2.mp hs.2.1.2.2.1
    rw [er]
    exact .inr (first 2 A2 s er hs.1 hA.2.1 hA.2.2 hs.2.1.1 hs.2.2)
  · have er : rad X.a L = 1 := by
      have h3 := hc3.mp hs.2.1.2.2.1
      have h2 := ne_of_false hc2 hs.2.1.2.2.2.1
      omega
    rw [er]
    exact .inl (empty 1 B1 s er hs.1 hB.1.2.1 hB.1.2.2 hs.2.1.1 hs.2.2)
  · have er : rad X.a L = 1 := by
      have h3 := hc3.mp hs.2.1.2.2.1
      have h2 := ne_of_false hc2 hs.2.1.2.2.2.1
      omega
    rw [er]
    exact .inr (first 1 B2 s er hs.1 hB.2.1 hB.2.2 hs.2.1.1 hs.2.2)
  · have er : rad X.a L = 3 := Decidable.byContradiction (ne_of_false hc3 hs.2.1.2.2.1)
    rw [er]
    exact .inl (empty 3 C1 s er hs.1 hC.1.2.1 hC.1.2.2 hs.2.1.1 hs.2.2)
  · have er : rad X.a L = 3 := Decidable.byContradiction (ne_of_false hc3 hs.2.1.2.2.1)
    rw [er]
    exact .inr (first 3 C2 s er hs.1 hC.2.1 hC.2.2 hs.2.1.1 hs.2.2)

end

/-- **A sweep's run with a list of live rows.** -/
theorem sweep_live (C : X.Ok N) (R : X.Rows p rs) (hk : NativeRustcX64.Placed code k)
    (hB : ∀ r, r = 1 ∨ r = 2 ∨ r = 3 → X.Call r) : X.SweepRun k := fun L o st O => by
  have hr := rad_cases (X := X) O.hi
  refine (first_run C R hk O).bindR fun s1 h => ?_
  have h1 : X.Run (X.AtNd k (rad X.a L) L o) s1 :=
    h.elim (fun h => .done _ h) fun h =>
      runs_run C R hk (hB _ hr) hr rs.length 0 s1 (Nat.le_add_left _ _) h.1 h.2
  exact h1.bindR fun s h => end_run C hk hr h

end

end WCx

/-- **`run_layers` for each value of `live`**, with a table of its own dimension, from the placed code and the contracts
of its three leaves, with 224 bytes of stack more than a leaf needs. It writes each return address that a call of the C library finds. -/
theorem run_layers_liveW [Host] {k NL N0 : Nat} (hk : NativeRustcX64.Placed code k) (h3 : OctIn NL) (h2 : QuadIn NL)
    (h1 : LoneIn NL) (hN : NL + 224 ≤ N0) {D : Nat} {ev tb : BitVec 64} {a : RunLayersArgs} {rt : Runtime} {Rd Wr : BitVec 64 → Prop}
    {m : MachineData} (hP : RunLayersLivePre (rt.budget + N0) D ev tb a m) (hR : ∀ q, LiveRd (rt.budget + N0) D ev tb a m q → Rd q)
    (hW : ∀ q, InRange a.bufPtr (8 * a.buf.length) q ∨ scratch m (rt.budget + N0) q → Wr q) :
    Eventually (RunStepW Host.exe rt.loose Rd Wr) (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      RunLayersLivePost (rt.budget + N0) D a m st.data) ⟨m, Kraken.label! runLayersLabel⟩ := by
  let X : WCx := ⟨rt.budget + N0, D, ev, tb, a, m, rt, Rd, Wr⟩
  have C : X.Ok N0 := ⟨hP, fun q hq => hR q (.inl hq), fun s hs q hq => hR q (.inr ⟨s, hs, hq⟩), hW, Nat.le_refl _,
    by omega⟩
  have hB := WCx.calls_of h3 h2 h1 hN C
  cases hl : a.live with
  | none => exact WCx.call_run C hk (WCx.sweep_all C hl hk hB)
  | some s => exact WCx.call_run C hk (WCx.sweep_live C (C.rowsOf (p := s.1) (rs := s.2) hl) hk hB)

/-- `run_layers_liveW` as a run of a claim's segment. -/
theorem run_layers_live [Host] {k NL N0 : Nat} (hk : NativeRustcX64.Placed code k) (h3 : OctIn NL) (h2 : QuadIn NL)
    (h1 : LoneIn NL) (hN : NL + 224 ≤ N0) : RunLayersLive N0 := fun _ _ _ _ _ _ _ _ hP hR hW =>
  runW_in (run_layers_liveW hk h3 h2 h1 hN hP hR hW)

#guard_axioms run_layers_live

end

end ProverAsm.Commit.X64.RunLayers.Wide
