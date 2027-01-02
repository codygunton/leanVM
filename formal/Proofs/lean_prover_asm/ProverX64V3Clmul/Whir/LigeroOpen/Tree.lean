module

public import ProverX64V3Clmul.Whir.LigeroOpen.TreeCuts
import all ProverX64V3Clmul.Whir.LigeroOpen.TreeCuts
public import ProverX64V3Clmul.Whir.LigeroOpen.TreeLeaves
import all ProverX64V3Clmul.Whir.LigeroOpen.TreeLeaves
public import ProverX64V3Clmul.Whir.LigeroOpen.LocalModel
public import ProverX64V3Clmul.Whir.LigeroOpen.HashCalls
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Realloc
public import ProverX64V3Clmul.Whir.LigeroOpen.Rows
import ProverAsm.Whir.Rec.OpenFirst.LocalClimb
import ProverAsm.Commit.X64.Merkle.Facts
import ProverAsm.Commit.X64.Merkle.EdgeA
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`: the local tree of the opened leaves

`tree_done`: from `c193`, where the groups are there, to `c356`, where the local tree's nodes below the cut are, or to a refused allocation. Without a cut there is no local tree.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Whir.Open (Has)
open ProverAsm.Statement.Commit (cutOf)
open ProverAsm.Statement.Keccak (LeafHashSpec HashManySpec leafHashStack hashManyStack)
open ProverAsm.Model.Merkle (flatStart)

set_option Elab.async false

@[expose] public section

/-! ## The edges -/

/-- The cut, as the shift's count, and the count of the leaves. -/
def ctS : Sym := .bin .and .W32 (.un .trunc .W32 (.var 28)) (.lit 63)
def nlS : Sym := .bin .shl .W64 (.var 35) ctS
/-- The count of the nodes, and their bytes. -/
def nnS : Sym := .bin .add .W64 (.bin .mul .W64 nlS (.lit 2)) (.lit 18446744073709551615)
def nbS : Sym := .bin .shl .W64 nnS (.lit 5)
/-- The nodes below the cut. -/
def lcS : Sym := .bin .sub .W64 (.var 57) (.bin .shr .W64 (.var 57) (.var 54))

def s193 : List (Nat × Sym) := [(36, .lit 1), (37, .lit 0), (44, nlS)]
def s193m : List (Nat × Sym) := [(44, nlS), (52, nnS), (53, nbS), (54, ctS)]
def s269 : List (Nat × Sym) := [(55, .var 44), (56, .lit 0), (57, .bin .add .W64 (.var 44) (.var 44))]
def s275 : List (Nat × Sym) := [(55, .bin .shr .W64 (.var 55) (.lit 1)), (56, .bin .add .W64 (.var 56) (.lit 1))]
def s295 : List (Nat × Sym) := [(37, lcS)]

theorem e193 : edgeC 656 s193 c193 c356 w193.S1 = true := by decide +kernel
theorem e193m : callC 656 s193m [(.rax, 51)] c193 c242 w193.S3 [] [] = true := by decide +kernel
theorem r193 : w193.S3.reg .rsp = some (.ptr 0 0) ∧ w193.S3.reg .rdi = some nbS := by decide +kernel
theorem e242r : edgeC 656 [] c242 c233 w242.S0 = true := by decide +kernel
theorem r233 : w233.S0.reg .rdi = some (.lit 1) := by decide +kernel
theorem e242 : edgeC 656 [] c242 c259 w242.S1 = true := by decide +kernel
theorem e259 : callC 656 [] [] c259 c269 w259.S0 [] [] = true := by decide +kernel
theorem r259 : w259.S0.reg .rsp = some (.ptr 0 0) ∧ w259.S0.reg .rdi = some (.ptr 0 384) ∧ w259.S0.reg .rsi = some (.var 25) ∧ w259.S0.reg .rdx = some (.bin .mul .W64 (.var 27) (.lit 8)) ∧ w259.S0.reg .rcx = some (.var 51) ∧
    w259.S0.reg .r8 = some (.var 44) := by decide +kernel
theorem m259 : (∀ i < 8, findWrite 0 (384 + i) w259.S0.mem = some (.lit 0, i)) ∧ (∀ i < 8, findWrite 0 (392 + i) w259.S0.mem = some (.lit 384, i)) ∧
    ∀ j < 25, fw (392 + 8 * j) (.lit 0) ∈ c259.words ∧ ∀ i < 8, findWrite 0 (400 + 8 * j + i) w259.S0.mem = none := by decide +kernel
theorem e269 : edgeC 656 s269 c269 c275 w269.S0 = true := by decide +kernel
theorem e275 : callC 656 s275 [] c275 c295 w275.S0 [] [] = true := by decide +kernel
theorem r275 : w275.S0.reg .rsp = some (.ptr 0 0) ∧ w275.S0.reg .rdi = some (.bin .add .W64 (.var 51) (.bin .shl .W64 (.bin .sub .W64 (.var 57) (.bin .shr .W64 (.var 57) (.un .trunc .W32 (.var 56)))) (.lit 5))) ∧
    w275.S0.reg .rsi = some (.bin .shl .W64 (.var 55) (.lit 5)) ∧ w275.S0.reg .rdx = some (.lit 64) ∧ w275.S0.reg .rcx = some (.label ".Lanon.8452a034753561ef8dfe2924a1481160.226") ∧
    w275.S0.reg .r8 = some (.bin .add .W64 (.var 51) (.bin .shl .W64 (.bin .sub .W64 (.var 57) (.bin .shr .W64 (.var 57) (.bin .add .W64 (.var 56) (.lit 1)))) (.lit 5))) ∧
    w275.S0.reg .r9 = some (.bin .shl .W64 (.bin .shr .W64 (.var 55) (.lit 1)) (.lit 5)) := by decide +kernel
theorem e295 : edgeC 656 [] c295 c275 w295.S0 = true := by decide +kernel
theorem e295r : callC 656 s295 [(.rax, 36)] c295 c320 w295.S3 [] [] = true := by decide +kernel
theorem r295 : w295.S3.reg .rsp = some (.ptr 0 0) ∧ w295.S3.reg .rdi = some (.var 51) ∧ w295.S3.reg .rsi = some (.var 53) ∧ w295.S3.reg .rdx = some (.lit 1) ∧ w295.S3.reg .rcx = some (.bin .shl .W64 lcS (.lit 5)) := by decide +kernel
theorem e320 : edgeC 656 [] c320 c356 w320.S0 = true := by decide +kernel
theorem r320 : w320.S1.reg .rdi = some (.lit 1) := by decide +kernel

/-! ## The facts -/

/-- What stays over the local tree, for a cut of four levels. -/
structure FT [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (g : Nat → BitVec 64) : Prop extends Gr v ob gp gc g where
  g44 : g 44 = BitVec.ofNat 64 v.ps.length
  g52 : g 52 = BitVec.ofNat 64 (2 * v.ps.length - 1)
  g53 : g 53 = BitVec.ofNat 64 (32 * (2 * v.ps.length - 1))
  g54 : g 54 = BitVec.ofNat 64 4
  cut : cutOf v.a.N = 4

/-- After `malloc`. -/
structure F242 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (new : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FT v ob gp gc g where
  blk : Blk (osG v ob gp gc) d.dmem
  got : Got (blks (osG v ob gp gc)) new (g 51) (32 * (2 * v.ps.length - 1))

/-- The block is there, and the hasher's state. -/
structure F259 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FT v ob gp gc g where
  blk : Blk (v.lvO lp 0 :: osG v ob gp gc) d.dmem
  g51 : g 51 = lp

/-- The leaves are hashed. -/
structure F269 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FT v ob gp gc g where
  blk : Blk (v.lvO lp 1 :: osG v ob gp gc) d.dmem
  g51 : g 51 = lp

/-- `t` levels above the leaves are hashed. -/
structure F275 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp : BitVec 64) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FT v ob gp gc g where
  blk : Blk (v.lvO lp (t + 1) :: osG v ob gp gc) d.dmem
  g51 : g 51 = lp
  g55 : g 55 = BitVec.ofNat 64 (v.ps.length / 2 ^ t)
  g56 : g 56 = BitVec.ofNat 64 t
  g57 : g 57 = BitVec.ofNat 64 (2 * v.ps.length)

/-- After `__rust_realloc`. -/
structure F320 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (new : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Gr v ob gp gc g where
  g37 : g 37 = BitVec.ofNat 64 v.lc
  g44 : g 44 = BitVec.ofNat 64 v.ps.length
  cut : cutOf v.a.N = 4
  ans : g 36 = 0 ∨ new = blks (v.locO (g 36) v.lc :: osG v ob gp gc) ∧ Blk (v.locO (g 36) v.lc :: osG v ob gp gc) d.dmem

end

public section

local notation "Ev" => Eventually (step1 Host.exe)

/-- A block more. -/
theorem Blk.cons {o : Obj} {os : List Obj} {d : DataMem} (h : Blk os d) (hn : ∀ y ∈ blks os, y ≠ o.b) (ho : o.P d) : Blk (o :: os) d :=
  ⟨List.nodup_cons.mpr ⟨fun hm ↦ hn _ hm rfl, h.nd⟩, fun y hy ↦ (List.mem_cons.mp hy).elim (fun e ↦ e ▸ ho) (h.all y)⟩

section
variable [Kraken.Labels] {E : Env}

/-- A number that is not zero, as `test` reads it. -/
theorem nz {a : Sym} {m : Nat} (ha : a.eval E = BitVec.ofNat 64 m) (h0 : 0 < m) (hm : m < 2 ^ 64) : (SBool.cmp .eq .W64 (.bin .and .W64 a a) (.lit 0)).eval E = false :=
  (ev0 a).trans (decide_eq_false fun e ↦ by
    have := congrArg BitVec.toNat (ha.symm.trans e)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm] at this
    have h : (0 : BitVec 64).toNat = 0 := rfl
    omega)

theorem msb_f {a : Sym} {m : Nat} (ha : a.eval E = BitVec.ofNat 64 m) (hm : m < 2 ^ 63) : (SBool.msb .W64 (.bin .and .W64 a a)).eval E = false := by
  show SBool.eval _ _ = _
  simp only [SBool.eval, Sym.eval, show Sym.eval E a = _ from ha]
  have h1 : (BitVec.ofNat 64 m).toNat = m := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [ChunkWalk.and64, BitVec.and_self, low_W64, BitVec.msb_eq_false_iff_two_mul_lt, h1]
  show 2 * m < 2 ^ 64
  omega

end

section
variable [Host] {x : Fx} {v : Vw} {ob gp lp : BitVec 64} {gc k t : Nat} {new : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState} (hv : Ok' x v)

/-- The count of the opened leaves. -/
theorem n_size {d : MachineData} {os : List Obj} (hv : Ok' x v) (hp : Hp x new d) (hb : Blk os d.dmem) (hm : v.rows ∈ os) (hn : v.rows.b ∈ new) : 0 < v.ps.length ∧ 48 * v.ps.length < 2 ^ 60 := by
  have h2 := (hp.size hn).2.1
  have h3 := (hb.all _ hm).1
  have h2 : 8 * v.rc < 2 ^ 63 := h2
  exact ⟨hv.n0, by omega⟩

omit [Host] in
theorem rows_osG : v.rows ∈ osG v ob gp gc := by simp [osG, osL]

theorem FT.keep {g' : Nat → BitVec 64} (h : FT v ob gp gc g) (hg : ∀ j < 55, g' j = g j) : FT v ob gp gc g' where
  toGh := h.toGh.keep fun j hj ↦ hg j (by omega)
  g30 := (hg _ (by decide)).trans h.g30
  g32 := (hg _ (by decide)).trans h.g32
  g33 := (hg _ (by decide)).trans h.g33
  g34 := (hg _ (by decide)).trans h.g34
  g35 := (hg _ (by decide)).trans h.g35
  g45 := (hg _ (by decide)).trans h.g45
  g44 := (hg _ (by decide)).trans h.g44
  g52 := (hg _ (by decide)).trans h.g52
  g53 := (hg _ (by decide)).trans h.g53
  g54 := (hg _ (by decide)).trans h.g54
  cut := h.cut

include hv

theorem F242.good : Good x k c242 new (F242 v ob gp gc new) := fun _ _ h hp ↦ ⟨h.toGh.regs hv hp trivial trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩
theorem F233.good : Good x k c233 new (fun g _ ↦ Gh v g) := fun _ _ h hp ↦ ⟨h.regs hv hp trivial trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩
theorem F259.good : Good x k c259 new (F259 v ob gp gc lp) := fun _ _ h hp ↦ ⟨h.toGh.regs hv hp trivial trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩
theorem F269.good : Good x k c269 new (F269 v ob gp gc lp) := fun _ _ h hp ↦ ⟨h.toGh.regs hv hp trivial trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩
theorem F275.good : Good x k c275 new (F275 v ob gp gc lp t) := fun _ _ h hp ↦ ⟨h.toGh.regs hv hp trivial trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩
theorem F275.good' : Good x k c295 new (F275 v ob gp gc lp t) := fun _ _ h hp ↦ ⟨h.toGh.regs hv hp trivial trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩
theorem F320.good : Good x k c320 new (F320 v ob gp gc new) := fun _ _ h hp ↦ ⟨h.toGh.regs hv hp trivial trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩
theorem F356.good : Good x k c356 new (F356 v ob gp gc lp) := fun g _ h hp ↦
  ⟨h.toGh.regs hv hp ⟨by show In x.Rd (g 4) 176; rw [h.g4]; exact hv.w, trivial⟩ trivial trivial .nil trivial, aliasOk ⟨alias0 rfl, trivial⟩⟩

/-- **The block of the local tree is asked for**, or there is no cut. -/
theorem t193 (hp : Placed code k) (hT : Tr x v) {Sr : Nat} (hmal : MallocSpec x.rt Sr) (hSr : Sr + 656 ≤ x.S) (h : HAt x k c193 (blks (osG v ob gp gc)) (F193 v ob gp gc) g st) :
    Ev (fun st' ↦ (∃ g', HAt x k c356 (blks (v.locs 1 ++ osG v ob gp gc)) (F356 v ob gp gc 1) g' st') ∨ ∃ new g', HAt x k c242 new (F242 v ob gp gc new) g' st') st := by
  have f := h.p
  obtain ⟨n0, n1⟩ := n_size hv h.hp f.blk rows_osG (mem_blks rows_osG)
  have hn := ps_length hT
  have ect : ctS.eval (c193.envAt k g st.data) = BitVec.ofNat 64 (cutOf v.a.N) := by
    show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (g 28)) (BitVec.ofNat 64 63) = _
    rw [f.g28]
    rcases cut_cases v.a.N with e | ⟨e, -⟩ <;> rw [e] <;> decide
  have enl : nlS.eval (c193.envAt k g st.data) = BitVec.ofNat 64 v.ps.length := (nv_shlv (gv f.g35) ect (by rcases cut_cases v.a.N with e | e <;> omega)).trans (by rw [hn])
  have enn : nnS.eval (c193.envAt k g st.data) = BitVec.ofNat 64 (2 * v.ps.length - 1) := (nv_neg (c := 1) (nv_mul enl 2) (by omega) (by decide) (by decide)).trans (num_eq (by omega))
  have enb : nbS.eval (c193.envAt k g st.data) = BitVec.ofNat 64 (32 * (2 * v.ps.length - 1)) := (nv_shl enn (n := 5) (by decide)).trans (num_eq (by omega))
  have q0 := nv_not (nv_eq (E := c193.envAt k g st.data) (gv f.g27) (nv_mul enl 48) (by omega) (by omega))
  have q1 := nz enl n0 (by omega)
  have q28 := ev0 (E := c193.envAt k g st.data) (.var 28)
  have q3 := nv_over (E := c193.envAt k g st.data) (.var 35) (.bin .shr .W64 nnS (.lit 59)) (msb_f enb (by omega))
    ((nv_not (nv_eq (nv_shr enn (by omega) (n := 59) (by decide)) (nv_lit 0) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)) (by decide))).trans (decide_eq_false (not_not.mpr (Nat.div_eq_of_lt (by omega)))))
  refine h.at2.walk hp w193 (by exact ⟨trivial, trivial, trivial, rfl, trivial, trivial⟩) ⟨fun st1 hl ↦ absurd (by omega) (isT q0 hl.2.1.1), fun st1 hl ↦ .done _ (.inl ?_), fun st1 hl ↦ absurd (q1.symm.trans hl.2.1.1) (by decide), fun st1 hl ↦ ?_,
    fun st1 hl ↦ absurd (q3.symm.trans hl.2.1.1) (by decide), trivial⟩
  · have hc : cutOf v.a.N = 0 := by
      have e := f.g28.symm.trans (isT q28 hl.2.1.1)
      rcases cut_cases v.a.N with h | ⟨h, -⟩
      · exact h
      · rw [h] at e; exact absurd e (by decide)
    rw [show v.locs 1 = [] from ite_eq_left hc, List.nil_append]
    refine ⟨_, h.to hv.ok (F356.good hv) hv.F hl e193 fun _ hs ↦ ?_⟩
    exact { toGh := f.toGh.keep fun j hj ↦ ChunkWalk.gOf_low (N := 30) (by decide) _ hj, g30 := f.g30, g32 := f.g32, g33 := f.g33, g34 := f.g34, g35 := f.g35, g45 := f.g45, g36 := rfl
            g37 := by rw [show v.lc = 0 from ite_eq_left hc]; rfl
            g44 := enl
            blk := by rw [show v.locs 1 = [] from ite_eq_left hc, List.nil_append]; exact f.blk.keep hs (fun _ ho ↦ mem_blks ho) fun _ _ _ _ ↦ noW }
  · have hc : cutOf v.a.N = 4 := by
      have e := isF q28 hl.2.1.2.2.1
      rcases cut_cases v.a.N with h | ⟨h, -⟩
      · exact absurd (f.g28.trans (by rw [h]; rfl)) e
      · exact h
    have hrdi : (reg st1.data .rdi).toNat = 32 * (2 * v.ps.length - 1) := by
      rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _ r193.2, enb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine (h.malloc hv.ok hl.1 hl.2.2 (Stp := fun _ ↦ False) hmal (by rw [hv.F]; exact hSr) r193.1 hrdi (by omega) rfl (σ := s193m) (res := [(.rax, 51)]) (lim := []) (P' := F242 v ob gp gc) (hv.F.symm ▸ e193m) fun d2 new' hg hp2 hs ↦ ?_).mono
      fun st2 h2 ↦ .inr ⟨_, _, (h2.resolve_right id).choose_spec⟩
    have hF : F242 v ob gp gc new' (gC s193m [(.rax, 51)] [] (c193.envAt k g st.data) d2) d2 :=
      { toGh := f.toGh.keep fun j hj ↦ by
          rw [gC_gok s193m [(.rax, 51)] [] _ d2 j (by have : (51 : Nat) ≠ j := by omega
                                                      simp [exOf, this.symm])]
          exact ChunkWalk.gOf_low (N := 30) (by decide) _ hj
        g30 := f.g30, g32 := f.g32, g33 := f.g33, g34 := f.g34, g35 := f.g35, g45 := f.g45, g44 := enl, g52 := enn, g53 := enb, g54 := hc ▸ ect, cut := hc
        blk := f.blk.keep hs (fun _ ho ↦ mem_blks ho) fun _ _ _ _ ↦ noW, got := hg }
    obtain ⟨r1, r2⟩ := F242.good (k := k) hv _ _ hF hp2
    exact ⟨r1, r2, hF⟩

omit hv in
/-- **The end for want of memory.** -/
theorem t233 (hp : Placed code k) (h : HAt x k c233 new (fun g _ ↦ Gh v g) g st) : Ev Runtime.AllocAbort st := by
  refine h.at2.walk hp w233 (by exact ⟨rfl, trivial⟩) ⟨fun st1 hl ↦ .done _ (.of_raw hl.2.2.1 ?_), trivial⟩
  rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _ r233]
  show BitVec.ofNat 64 1 ≠ 0
  decide

omit hv in
/-- The blocks where the first one, the local tree's, changes by a write inside it. -/
theorem Blk.tree {os : List Obj} {d d' : DataMem} {l l' : Nat} (hp : Hp x (blks (v.lvO lp l :: os)) st.data) (hd : d = st.data.dmem) (h : Blk (v.lvO lp l :: os) d) {b : BitVec 64} {n : Nat}
    (hs : Same x (blks (v.lvO lp l :: os)) d d' (InRange b n)) (hb : ∀ q, InRange b n q → InRange lp (32 * (2 * v.ps.length - 1)) q) (hP : (v.lvO lp l').P d') : Blk (v.lvO lp l' :: os) d' := by
  subst hd
  exact h.head hs rfl (fun y hy q hq hW ↦ hp.off (mem_blks (List.mem_cons_of_mem _ hy)) (mem_blks (o := v.lvO lp l) List.mem_cons_self) (h.ne hy) hq (hb q hW)) hP

/-- **The hasher's state is made**, or `malloc` was refused. -/
theorem t242 (hp : Placed code k) (h : HAt x k c242 new (F242 v ob gp gc new) g st) :
    Ev (fun st' ↦ (∃ lp g', HAt x k c259 (blks (v.lvO lp 0 :: osG v ob gp gc)) (F259 v ob gp gc lp) g' st') ∨ Runtime.AllocAbort st') st := by
  have f := h.p
  have q := ev0 (E := c242.envAt k g st.data) (.var 51)
  refine h.at2.walk hp w242 (by exact ⟨trivial, trivial, trivial⟩) ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ .done _ (.inl ?_), trivial⟩
  · exact (t233 hp (h.to hv.ok (F233.good hv) hv.F hl e242r fun _ _ ↦ f.toGh.keep fun j hj ↦ rfl)).mono fun _ h ↦ .inr h
  obtain ⟨-, -, rfl, hne⟩ := f.got.resolve_left fun h' ↦ isF q hl.2.1.1 h'.1
  have hb : Blk (v.lvO (g 51) 0 :: osG v ob gp gc) st.data.dmem := f.blk.cons (o := v.lvO (g 51) 0) hne fun l hl ↦ absurd hl (Nat.not_lt_zero l)
  have h : HAt x k c242 (blks (v.lvO (g 51) 0 :: osG v ob gp gc)) (F242 v ob gp gc _) g st := h
  exact ⟨g 51, _, h.to hv.ok (F259.good hv) hv.F hl e242 fun _ hs ↦ { toFT := f.toFT.keep fun _ _ ↦ rfl, blk := hb.keep hs (fun _ ho ↦ mem_blks ho) fun _ _ _ _ ↦ noW, g51 := rfl }⟩

/-- **The leaves are hashed.** -/
theorem t259 (hp : Placed code k) (hT : Tr x v) (hTb : Tabs x) {Sk : Nat} (hlh : LeafHashSpec x.rt Sk) (hS : leafHashStack Sk + 656 ≤ x.S)
    (h : HAt x k c259 (blks (v.lvO lp 0 :: osG v ob gp gc)) (F259 v ob gp gc lp) g st) :
    Ev (fun st' ↦ ∃ g', HAt x k c269 (blks (v.lvO lp 1 :: osG v ob gp gc)) (F269 v ob gp gc lp) g' st') st := by
  have f := h.p
  have hb := f.blk
  refine h.at2.walk hp w259 (by exact ⟨rfl, trivial⟩) ⟨fun st1 hl ↦ ?_, trivial⟩
  have mro := List.mem_cons_of_mem (v.lvO lp 0) (rows_osG (v := v) (ob := ob) (gp := gp) (gc := gc))
  have mr : v.rows.b ∈ blks (v.lvO lp 0 :: osG v ob gp gc) := mem_blks (List.mem_cons_of_mem _ rows_osG)
  obtain ⟨n0, n1⟩ := n_size hv h.hp f.blk mro (mem_blks mro)
  have hrc : 8 * (48 * v.ps.length) ≤ 8 * v.rc := (f.blk.all _ mro).1
  have hb0 : (c259.regions g)[0]? = some (g 17, 664) := rfl
  have w0 := HAt.wroteW (A := c259) hl.1 hb0 (o := 384) (by decide) (v := .lit 0) fun i hi ↦ m259.1 i hi
  have w1 := HAt.wroteW (A := c259) hl.1 hb0 (o := 392) (by decide) (v := .lit 384) fun i hi ↦ m259.2.1 i hi
  refine (h.leafHash hv.ok hTb hl.1 hl.2.2 hlh (by rw [hv.F]; exact hS) r259.1 rfl (B := c269) rfl (σ := []) (hv.F.symm ▸ e259) (p := lp) (p' := v.rb) (sz := 32 * (2 * v.ps.length - 1)) (sz' := 8 * v.rc) (o := 384) (rb := 384)
    (cnt := v.ps.length) (im := 0) (s := Vector.replicate 25 0) (by decide) (by rw [hv.F]; decide) (mem_blks (o := v.lvO lp 0) List.mem_cons_self) mr (hb.ne rows_osG).symm
    ((hl.1.regs .rdi _ r259.2.1).trans (eval_ptr (env := c259.envAt k g st.data) hb0 384)) ((hl.1.regs .rsi _ r259.2.2.1).trans f.g25)
    (by rw [show reg st1.data .rdx = _ from hl.1.regs .rdx _ r259.2.2.2.1, nv_mul (gv (E := c259.envAt k g st.data) f.g27) 8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    ((hl.1.regs .rcx _ r259.2.2.2.2.1).trans f.g51) (by rw [show reg st1.data .r8 = _ from hl.1.regs .r8 _ r259.2.2.2.2.2, gv (E := c259.envAt k g st.data) f.g44, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) n0 (by decide) (by omega) (by omega)
    ⟨ProverAsm.Whir.Rec.OpenFirst.low_word w0 (by decide), by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, shift_add]; exact w1, fun h ↦ absurd h (by decide)⟩ ?_ (P' := F269 v ob gp gc lp) fun d2 hd hp2 hs ↦ ?_).mono
    fun st2 h2 ↦ ⟨_, h2⟩
  · rw [ProverAsm.Commit.X64.Merkle.lanesBytes_zero]
    intro i hi
    have hi : i < 200 := by rwa [List.length_replicate] at hi
    have := (HAt.known h hl.1 (w := fw (392 + 8 * (i / 8)) (.lit 0)) (m259.2.2 (i / 8) (by omega)).1 rfl hb0 (show 392 + 8 * (i / 8) + 8 + 8 ≤ 664 by omega) fun j hj ↦ by
      rw [show (fw (392 + 8 * (i / 8)) (.lit 0)).off + j = 400 + 8 * (i / 8) + j by show 392 + 8 * (i / 8) + 8 + j = _; omega]; exact (m259.2.2 (i / 8) (by omega)).2 j hj).byte (i := i % 8) (Nat.mod_lt _ (by decide))
    rw [show (fw (392 + 8 * (i / 8)) (.lit 0)).off = 400 + 8 * (i / 8) by show 392 + 8 * (i / 8) + 8 = _; omega, shift_add] at this
    rw [show 400 + 8 * (i / 8) + i % 8 = 400 + i by omega] at this
    show st1.data.dmem.get? (g 17 + BitVec.ofNat 64 384 + BitVec.ofNat 64 16 + BitVec.ofNat 64 i) = _
    rw [shift_add, shift_add, show 384 + (16 + i) = 400 + i by omega, this, List.getElem_replicate]
    show some (UInt8.ofNat (0 / 256 ^ (i % 8))) = some 0
    rw [Nat.zero_div]
    rfl
  · rw [rows_read hT (f.blk.all _ mro) fun i hi ↦ (h.hp.byte mr (inRange_lt (by show i < 8 * v.rc; omega))).1] at hd
    have hF : F269 v ob gp gc lp (gC [] [] [] (c259.envAt k g st.data) d2) d2 :=
      { toFT := f.toFT.keep fun j _ ↦ rfl
        g51 := f.g51
        blk := Blk.tree h.hp rfl hb hs (fun q hq ↦ Nat.lt_of_lt_of_le hq (by omega)) fun l hl ↦ by
          obtain rfl : l = 0 := by omega
          have e0 : flatStart v.ps.length 0 = 0 := Nat.sub_self _
          refine ⟨?_, by rw [e0, Nat.pow_zero, Nat.div_one]; omega⟩
          rw [Vw.lvA, e0, Nat.mul_zero, BitVec.add_zero, Nat.pow_zero, Nat.div_one]
          exact leaves_level hT hd }
    obtain ⟨r1, r2⟩ := F269.good (k := k) hv _ _ hF hp2
    exact ⟨r1, r2, hF⟩

/-- **Before the first level.** -/
theorem t269 (hp : Placed code k) (h : HAt x k c269 (blks (v.lvO lp 1 :: osG v ob gp gc)) (F269 v ob gp gc lp) g st) :
    Ev (fun st' ↦ ∃ g', HAt x k c275 (blks (v.lvO lp (0 + 1) :: osG v ob gp gc)) (F275 v ob gp gc lp 0) g' st') st := by
  have f := h.p
  refine h.at2.walk hp w269 (by exact ⟨trivial, trivial⟩) ⟨fun st1 hl ↦ .done _ ⟨_, h.to hv.ok (F275.good hv) hv.F hl e269 fun _ hs ↦ ?_⟩, trivial⟩
  exact { toFT := f.toFT.keep fun j hj ↦ ChunkWalk.gOf_low (N := 55) (by decide) _ hj
          blk := f.blk.keep hs (fun _ ho ↦ mem_blks ho) fun _ _ _ _ ↦ noW
          g51 := f.g51, g55 := f.g44.trans (by rw [Nat.pow_zero, Nat.div_one]), g56 := rfl
          g57 := (nv_add (gv (E := c269.envAt k g st.data) f.g44) (gv f.g44)).trans (num_eq (by omega)) }

/-- **A level is hashed.** -/
theorem t275 (hp : Placed code k) (hT : Tr x v) (hTb : Tabs x) {Sk : Nat} (hhm : HashManySpec x.rt Sk) (hS : hashManyStack Sk + 656 ≤ x.S) (ht : t < 4)
    (h : HAt x k c275 (blks (v.lvO lp (t + 1) :: osG v ob gp gc)) (F275 v ob gp gc lp t) g st) :
    Ev (fun st' ↦ ∃ g', HAt x k c295 (blks (v.lvO lp (t + 2) :: osG v ob gp gc)) (F275 v ob gp gc lp (t + 1)) g' st') st := by
  have f := h.p
  have mr := List.mem_cons_of_mem (v.lvO lp (t + 1)) (rows_osG (v := v) (ob := ob) (gp := gp) (gc := gc))
  obtain ⟨n0, n1⟩ := n_size hv h.hp f.blk mr (mem_blks mr)
  have hn : v.ps.length = 16 * v.gs.length := (ps_length hT).trans (by rw [f.cut]; omega)
  have hg0 : 0 < v.gs.length := by omega
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := ProverAsm.Whir.Rec.OpenFirst.climb_nums hn hg0 ht
  obtain ⟨c, hc⟩ : ∃ c, c = v.ps.length / 2 ^ (t + 1) := ⟨_, rfl⟩
  rw [← hc] at c1 c2 c9
  have g55 := f.g55
  rw [c1] at g55
  have e56 : (Sym.un .trunc .W32 (.var 56)).eval (c275.envAt k g st.data) = BitVec.ofNat 64 t := (nv_trunc (gv f.g56)).trans (by rw [Nat.mod_eq_of_lt (by omega)])
  have e56' : (Sym.bin .add .W64 (.var 56) (.lit 1)).eval (c275.envAt k g st.data) = BitVec.ofNat 64 (t + 1) := nv_add (gv f.g56) (nv_lit 1)
  have e55 : (Sym.bin .shr .W64 (.var 55) (.lit 1)).eval (c275.envAt k g st.data) = BitVec.ofNat 64 c := (nv_shr (gv g55) (by omega) (n := 1) (by decide)).trans (num_eq (by omega))
  have place : ∀ {y : Sym} {u : Nat}, y.eval (c275.envAt k g st.data) = BitVec.ofNat 64 u → u < 64 → 2 * v.ps.length / 2 ^ u ≤ 2 * v.ps.length →
      (Sym.bin .add .W64 (.var 51) (.bin .shl .W64 (.bin .sub .W64 (.var 57) (.bin .shr .W64 (.var 57) y)) (.lit 5))).eval (c275.envAt k g st.data) = lp + BitVec.ofNat 64 (32 * (2 * v.ps.length - 2 * v.ps.length / 2 ^ u)) := fun {y u} hy hu hle ↦
    (ProverX64V3Clmul.Whir.Open.HeapWalk.gp f.g51 (nv_shl (nv_sub (gv f.g57) ((nv_shrv (gv f.g57) hy (by omega) hu).trans (by rw [Nat.shiftRight_eq_div_pow])) hle) (n := 5) (by decide))).trans (by rw [Nat.mul_comm]; rfl)
  refine h.at2.walk hp w275 (by exact ⟨rfl, trivial⟩) ⟨fun st1 hl ↦ ?_, trivial⟩
  refine (h.hashMany hv.ok hTb hl.1 hl.2.2 hhm (by rw [hv.F]; exact hS) r275.1 rfl (B := c295) rfl (σ := s275) (hv.F.symm ▸ e275) (p := lp) (sz := 32 * (2 * v.ps.length - 1)) (o := 32 * flatStart v.ps.length t) (o' := 32 * flatStart v.ps.length (t + 1))
    (cnt := c) (mem_blks (o := v.lvO lp (t + 1)) List.mem_cons_self) ((hl.1.regs .rdi _ r275.2.1).trans (by rw [c4]; exact place e56 (by omega) c5))
    (by rw [show reg st1.data .rsi = _ from hl.1.regs .rsi _ r275.2.2.1, nv_shl (gv (E := c275.envAt k g st.data) g55) (n := 5) (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    (by rw [show reg st1.data .rdx = _ from hl.1.regs .rdx _ r275.2.2.2.1]; rfl) (hl.1.regs .rcx _ r275.2.2.2.2.1)
    ((hl.1.regs .r8 _ r275.2.2.2.2.2.1).trans (by rw [c6]; exact place e56' (by omega) c7))
    (by rw [show reg st1.data .r9 = _ from hl.1.regs .r9 _ r275.2.2.2.2.2.2, nv_shl e55 (n := 5) (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) c2 (by omega) (by omega)
    (P' := F275 v ob gp gc lp (t + 1)) fun d2 hd hp2 hs ↦ ?_).mono fun st2 h2 ↦ ⟨_, h2⟩
  rw [show 64 * c = 32 * (v.ps.length / 2 ^ t) by omega] at hd
  have hlo : ∀ j < 55, gC s275 [] [] (c275.envAt k g st.data) d2 j = g j := fun j hj ↦ ChunkWalk.gOf_low (N := 55) (by decide) _ hj
  have hsz := (h.hp.size (mem_blks (o := v.lvO lp (t + 1)) List.mem_cons_self)).2.2.2
  have hsz : lp.toNat + 32 * (2 * v.ps.length - 1) < 2 ^ 64 := hsz
  have hin : ∀ q, InRange (lp + BitVec.ofNat 64 (32 * flatStart v.ps.length (t + 1))) (32 * c) q → ∃ i < 32 * c, q = lp + BitVec.ofNat 64 (32 * flatStart v.ps.length (t + 1) + i) := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := exists_off (b := (lp + BitVec.ofNat 64 (32 * flatStart v.ps.length (t + 1)), 32 * c)) hq
    exact ⟨i, hi, shift_add _ _ _⟩
  have hF : F275 v ob gp gc lp (t + 1) (gC s275 [] [] (c275.envAt k g st.data) d2) d2 :=
    { toFT := f.toFT.keep hlo
      g51 := f.g51, g55 := hc ▸ e55, g56 := e56', g57 := f.g57
      blk := Blk.tree h.hp rfl f.blk hs (fun q hq ↦ by obtain ⟨i, hi, rfl⟩ := hin q hq; exact inRange_lt (by omega)) (lvO_succ hn hg0 ht (f.blk.all _ List.mem_cons_self) (fun i hi ↦ ?_) ?_) }
  · obtain ⟨r1, r2⟩ := F275.good' (k := k) hv _ _ hF hp2
    exact ⟨r1, r2, hF⟩
  · refine hs _ (.inr (.inr ⟨_, mem_blks (o := v.lvO lp (t + 1)) List.mem_cons_self, inRange_lt (a := lp) (by show i < 32 * (2 * v.ps.length - 1); omega)⟩)) fun hq ↦ ?_
    obtain ⟨j, hj, e⟩ := hin _ hq
    have := (addr_inj (by omega) (by omega)).mp e
    omega
  · rw [show v.ps.length / 2 ^ t / 2 = c by omega]
    exact hd

/-- **After a level**: the next one, or the block is cut to the levels below the cut. -/
theorem t295 (hp : Placed code k) (hT : Tr x v) {Sr : Nat} (hre : RustReallocSpec x.rt Sr) (hS : Sr + 656 ≤ x.S) (ht : t ≤ 4) (h : HAt x k c295 (blks (v.lvO lp (t + 1) :: osG v ob gp gc)) (F275 v ob gp gc lp t) g st) :
    Ev (fun st' ↦ (t < 4 ∧ ∃ g', HAt x k c275 (blks (v.lvO lp (t + 1) :: osG v ob gp gc)) (F275 v ob gp gc lp t) g' st') ∨ ∃ new g', HAt x k c320 new (F320 v ob gp gc new) g' st') st := by
  have f := h.p
  have mr := List.mem_cons_of_mem (v.lvO lp (t + 1)) (rows_osG (v := v) (ob := ob) (gp := gp) (gc := gc))
  have ml : (lp, 32 * (2 * v.ps.length - 1)) ∈ blks (v.lvO lp (t + 1) :: osG v ob gp gc) := mem_blks (o := v.lvO lp (t + 1)) List.mem_cons_self
  obtain ⟨n0, n1⟩ := n_size hv h.hp f.blk mr (mem_blks mr)
  have hn : v.ps.length = 16 * v.gs.length := (ps_length hT).trans (by rw [f.cut]; omega)
  have hlc : v.lc = flatStart v.ps.length 4 := by unfold Vw.lc; rw [f.cut]; rfl
  have hlc' : v.lc = 2 * v.ps.length - (2 * v.ps.length) >>> 4 := hlc
  have hsh : (2 * v.ps.length) >>> 4 = 2 * v.gs.length := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hl1 : 0 < v.lc ∧ v.lc < 2 * v.ps.length - 1 := by omega
  have elc : lcS.eval (c295.envAt k g st.data) = BitVec.ofNat 64 v.lc := (nv_sub (gv f.g57) (nv_shrv (gv f.g57) (gv f.g54) (by omega) (by decide)) (by omega)).trans (num_eq hlc'.symm)
  have q := nv_not (nv_eq (E := c295.envAt k g st.data) (gv (f.g28.trans (by rw [f.cut]))) (gv f.g56) (by decide) (by omega))
  have q1 := nv_lt elc (gv (E := c295.envAt k g st.data) f.g52) (by omega) (by omega)
  have q2 := nz elc hl1.1 (by omega)
  refine h.at2.walk hp w295 (by exact ⟨trivial, trivial, trivial, rfl, trivial, trivial⟩) ⟨fun st1 hl ↦ .done _ (.inl ⟨by have := isT q hl.2.1.1; omega, _, h.to hv.ok (F275.good hv) hv.F hl e295 fun _ hs ↦ ?_⟩),
    fun st1 hl ↦ absurd hl1.2 (isT (nv_not q1) hl.2.1.1), fun st1 hl ↦ absurd (q2.symm.trans hl.2.1.1) (by decide), fun st1 hl ↦ ?_, fun st1 hl ↦ absurd hl1.2 (isF q1 (Bool.or_eq_false_iff.mp hl.2.1.1).1), trivial⟩
  · exact { toFT := f.toFT.keep fun _ _ ↦ rfl, blk := f.blk.keep hs (fun _ ho ↦ mem_blks ho) fun _ _ _ _ ↦ noW, g51 := f.g51, g55 := f.g55, g56 := f.g56, g57 := f.g57 }
  obtain rfl : t = 4 := by have := isF q hl.2.1.2.2.2.1; omega
  obtain ⟨-, hsl⟩ := h.leaf hv.ok hl.1 (lim := []) (by rw [hv.F]; decide +kernel) fun _ h ↦ absurd h List.not_mem_nil
  have hlv := (v.lvO lp 5).stay _ _ (same_blk hsl ml fun _ _ ↦ noW) (f.blk.all _ List.mem_cons_self)
  refine (h.realloc hv.ok hl.1 hl.2.2 hre (by rw [hv.F]; exact hS) r295.1 (kp := blks (osG v ob gp gc)) ml ((hl.1.regs .rdi _ r295.2.1).trans f.g51)
    (by rw [show reg st1.data .rsi = _ from hl.1.regs .rsi _ r295.2.2.1, gv (E := c295.envAt k g st.data) f.g53, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    ⟨0, by rw [show reg st1.data .rdx = _ from hl.1.regs .rdx _ r295.2.2.2.1]; rfl⟩ (n := 32 * v.lc)
    (by rw [show reg st1.data .rcx = _ from hl.1.regs .rcx _ r295.2.2.2.2, nv_shl elc (n := 5) (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) (by omega)
    (fun y ↦ ⟨fun hy ↦ ⟨List.mem_cons_of_mem _ hy, fun e ↦ by subst e; exact (List.nodup_cons.mp f.blk.nd).1 hy⟩, fun hy ↦ (List.mem_cons.mp hy.1).resolve_left hy.2⟩) (h.regs.noblk rfl) (B := c320) rfl (σ := s295) (res := [(.rax, 36)]) (lim := [])
    (hv.F.symm ▸ e295r) (P' := F320 v ob gp gc) fun d2 new' hp2 ha ↦ ?_).mono fun st2 ⟨new', h2⟩ ↦ .inr ⟨new', _, h2⟩
  have hF : F320 v ob gp gc new' (gC s295 [(.rax, 36)] [] (c295.envAt k g st.data) d2) d2 :=
    { toGh := f.toGh.keep fun j hj ↦ by
        rw [gC_gok s295 [(.rax, 36)] [] _ d2 j (by have : (36 : Nat) ≠ j := by omega
                                                   simp [exOf, this.symm])]
        exact ChunkWalk.gOf_low (N := 30) (by decide) _ hj
      g30 := f.g30, g32 := f.g32, g33 := f.g33, g34 := f.g34, g35 := f.g35, g45 := f.g45, g37 := elc, g44 := f.g44, cut := f.cut
      ans := by
        rcases ha with ⟨ha, -⟩ | ⟨-, rfl, hne, hby, hsm, -⟩
        · exact .inl ha
        · have hos : Blk (osG v ob gp gc) st.data.dmem := ⟨(List.nodup_cons.mp f.blk.nd).2, fun o ho ↦ f.blk.all o (List.mem_cons_of_mem _ ho)⟩
          refine .inr ⟨rfl, (hos.keep hsm (fun _ ho ↦ mem_blks ho) fun o ho q hq hW ↦ hW.elim noW fun hW ↦ h.hp.off (mem_blks (List.mem_cons_of_mem _ ho)) ml (f.blk.ne ho) hq hW).cons hne
            (locs_of hn f.cut hlv fun i hi ↦ hby i (by omega))⟩ }
  obtain ⟨r1, r2⟩ := F320.good (k := k) hv _ _ hF hp2
  exact ⟨r1, r2, hF⟩

/-- **`__rust_realloc`'s answer.** -/
theorem t320 (hp : Placed code k) (h : HAt x k c320 new (F320 v ob gp gc new) g st) :
    Ev (fun st' ↦ (∃ lp g', HAt x k c356 (blks (v.locs lp ++ osG v ob gp gc)) (F356 v ob gp gc lp) g' st') ∨ Runtime.AllocAbort st') st := by
  have f := h.p
  have q := nv_not (ev0 (E := c320.envAt k g st.data) (.var 36))
  refine h.at2.walk hp w320 (by exact ⟨trivial, rfl, trivial⟩) ⟨fun st1 hl ↦ .done _ (.inl ?_), fun st1 hl ↦ .done _ (.inr (.of_raw hl.2.2.1 ?_)), trivial⟩
  · obtain ⟨rfl, hb⟩ := f.ans.resolve_left (isT q hl.2.1.1)
    have e : v.locs (g 36) = [v.locO (g 36) v.lc] := ite_eq_right (by rw [f.cut]; decide)
    refine ⟨g 36, ?_⟩
    rw [e]
    refine ⟨_, h.to hv.ok (F356.good hv) hv.F hl e320 fun _ hs ↦ ?_⟩
    exact { toGr := f.toGr, g36 := rfl, g37 := f.g37, g44 := f.g44, blk := by rw [e]; exact hb.keep hs (fun _ ho ↦ mem_blks ho) fun _ _ _ _ ↦ noW }
  · rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _ r320]
    show BitVec.ofNat 64 1 ≠ 0
    decide

/-- **The levels**, from the one after `t` on. -/
theorem levels (hp : Placed code k) (hT : Tr x v) (hTb : Tabs x) {Sk Sr : Nat} (hhm : HashManySpec x.rt Sk) (hre : RustReallocSpec x.rt Sr) (hS : hashManyStack Sk + 656 ≤ x.S) (hSr : Sr + 656 ≤ x.S) :
    ∀ (n t : Nat) (g : Nat → BitVec 64) (st : MachineState), 4 - t ≤ n → t < 4 → HAt x k c275 (blks (v.lvO lp (t + 1) :: osG v ob gp gc)) (F275 v ob gp gc lp t) g st →
      Ev (fun st' ↦ ∃ new g', HAt x k c320 new (F320 v ob gp gc new) g' st') st
  | 0, t, g, st, hn, ht, h => by omega
  | n + 1, t, g, st, hn, ht, h => (t275 hv hp hT hTb hhm hS ht h).bind fun st1 ⟨g1, h1⟩ ↦ (t295 hv hp hT hre hSr (by omega) h1).bind fun st2 h2 ↦ by
    rcases h2 with ⟨ht', g2, h2⟩ | h2
    · exact levels hp hT hTb hhm hre hS hSr n (t + 1) g2 st2 (by omega) ht' h2
    · exact .done _ h2

/-- **The local tree**, from the groups on, or a refused allocation. -/
theorem tree_done (hp : Placed code k) (hT : Tr x v) (hTb : Tabs x) {Sm Sk Sr : Nat} (hmal : MallocSpec x.rt Sm) (hlh : LeafHashSpec x.rt Sk) (hhm : HashManySpec x.rt Sk) (hre : RustReallocSpec x.rt Sr) (hSm : Sm + 656 ≤ x.S)
    (hSk : leafHashStack Sk + 656 ≤ x.S) (hSr : Sr + 656 ≤ x.S) (h : HAt x k c193 (blks (osG v ob gp gc)) (F193 v ob gp gc) g st) :
    Ev (fun st' ↦ (∃ lp g', HAt x k c356 (blks (v.locs lp ++ osG v ob gp gc)) (F356 v ob gp gc lp) g' st') ∨ Runtime.AllocAbort st') st :=
  (t193 hv hp hT hmal hSm h).bind fun st1 h1 ↦ by
    rcases h1 with h1 | ⟨new, g1, h1⟩
    · exact .done _ (.inl ⟨1, h1⟩)
    · refine (t242 hv hp h1).bind fun st2 h2 ↦ ?_
      rcases h2 with ⟨lp, g2, h2⟩ | h2
      · exact (t259 hv hp hT hTb hlh hSk h2).bind fun st2 ⟨g2, h2⟩ ↦ (t269 hv hp h2).bind fun st3 ⟨g3, h3⟩ ↦ (levels hv hp hT hTb hhm hre (by unfold leafHashStack at hSk; omega) hSr 4 0 g3 st3 (by decide) (by decide) h3).bind fun st4 ⟨new4, g4, h4⟩ ↦ t320 hv hp h4
      · exact .done _ (.inr h2)

end

end

#guard_axioms tree_done

end ProverX64V3Clmul.Whir.LigeroOpen
