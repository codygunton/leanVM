module

public import ProverAsm.Runtime.X64.Topology.HashSet.RehashCopy
public import ProverAsm.Runtime.X64.Topology.PerfCores.Segments
public import ProverAsm.Runtime.X64.Topology.PerfCores.SetFree
public import ProverAsm.Runtime.X64.Topology.PerfCores.Siblings.Masks

/-!
# The loop over the CPUs: its state

`Hs … d σ ctrl t Lx ex m`: a state of `perf_cores` (`Cr`) that holds the set `t`: the blocks of its strings and of its
table, the blocks `Lx` besides, the set's four words and the words `ex` of the frame. It is `SetHeld` with the set's
words among the kept ones (`Hs.of_held`, `Hs.held`).

- `Hs.step`, `Hs.leaf`: a walk that writes the frame only. `leaf_word`, `leaf_kept`, `leaf_regs`, `leaf_conds`: what a
  leaf says of a word of the frame, of the registers it leaves alone and of its branches.
- `Hs.call`, `Hs.quiet`, `Hs.free`: a call.
-/

namespace ProverAsm.Runtime.Topo.PerfCores.Siblings

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open ProverAsm.Runtime.Topo.HashSet.Rehash (TabMem tabBlk oldAt ctrl_eq bucket_base word_lt)
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (scratch_iff)
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

@[expose] public section

/-- The set's four words. -/
abbrev sw (ctrl : BitVec 64) (t : SetTab) : List (Nat × BitVec 64) :=
  [(328, ctrl), (336, BitVec.ofNat 64 t.mask), (344, BitVec.ofNat 64 t.growth), (352, BitVec.ofNat 64 t.items)]

/-- The kept offsets, those of the words `ex` being `os`. -/
abbrev offs (os : List Nat) : List Nat := os ++ [328, 336, 344, 352] ++ pu.map (·.2) ++ [fsz]

/-- **A state that holds the set.** -/
structure Hs [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (d : Nat) (σ : RtState) (ctrl : BitVec 64) (t : SetTab) (Lx : List Blk) (ex : List (Nat × BitVec 64))
    (m : MachineData) : Prop where
  cr : Cr rt S σ0 tb R m0 d σ (strB t t.fullList ++ (setBlk ctrl t ++ Lx)) (ex ++ sw ctrl t) m
  tab : t.mask ≠ 0 → TabMem m.dmem (oldAt ctrl t) (t.mask + 1) t ∧ ctrl.toNat % 16 = 0
  ok : SetOk t

/-- **A call's return**, at `j`: the state, the callee-saved registers and the bytes of the blocks `Lx`. -/
def Ret [Host] (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (ctrl : BitVec 64) (t : SetTab) (Lx : List Blk) (ex : List (Nat × BitVec 64)) (j : Nat) (m : MachineData)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + j) ∧ (∃ σ, Hs rt S σ0 tb R m0 8 σ ctrl t Lx ex st.data) ∧
    (∀ r, calleeSaved r = true → reg st.data r = reg m r) ∧
    ∀ b ∈ Lx, ∀ p, InRange b.1 b.2 p → st.data.dmem.get? p = m.dmem.get? p

end

public section

theorem missOk_os {ex : List (Nat × BitVec 64)} {os : List Nat} {ctrl : BitVec 64} {t : SetTab}
    {lim : List (Nat × Nat × Nat)} (hos : ex.map (·.1) = os) (h : missOk (offs os) lim = true) :
    missOk (kept (ex ++ sw ctrl t)) lim = true := by
  rw [kept, List.map_append, hos]
  exact h

theorem keptOk_os {ex : List (Nat × BitVec 64)} {os : List Nat} {ctrl : BitVec 64} {t : SetTab}
    (hos : ex.map (·.1) = os) (h : (offs os).all (fun o ↦ decide (8 ≤ o) && decide (o ≤ fsz)) = true) :
    keptOk (ex ++ sw ctrl t) = true := by
  rw [keptOk, kept, List.map_append, hos]
  exact h

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {tb ctrl : BitVec 64} {t : SetTab}
  {R L Lx Lx' : List Blk} {m0 m : MachineData} {ex ex' : List (Nat × BitVec 64)} {d : Nat}

/-! ## The state -/

theorem Hs.tbl (h : Hs rt S σ0 tb R m0 d σ ctrl t Lx ex m) (h0 : t.mask ≠ 0) :
    Tb ctrl t [tabBlk (oldAt ctrl t) (t.mask + 1)] :=
  ⟨h.ok, h.ok.small.resolve_left h0, (h.tab h0).2, List.mem_singleton_self _⟩

/-- The table's block is one of the blocks. -/
theorem Hs.mem (h : Hs rt S σ0 tb R m0 d σ ctrl t Lx ex m) (h0 : t.mask ≠ 0) :
    tabBlk (oldAt ctrl t) (t.mask + 1) ∈ strB t t.fullList ++ (setBlk ctrl t ++ Lx) := by
  rw [(h.tbl h0).setBlk_eq]
  exact List.mem_append_right _ List.mem_cons_self

theorem Hs.lt (h : Hs rt S σ0 tb R m0 d σ ctrl t Lx ex m) (h0 : t.mask ≠ 0) : 25 * (t.mask + 1) + 16 < 2 ^ 64 :=
  h.cr.blk_lt (h.mem h0)

theorem Hs.small (h : Hs rt S σ0 tb R m0 d σ ctrl t Lx ex m) :
    t.mask < 2 ^ 60 ∧ t.growth < 2 ^ 64 ∧ t.items < 2 ^ 64 := by
  have h1 := capOf_lt t.mask
  have h2 := h.ok.growth
  by_cases h0 : t.mask = 0
  · omega
  · have h3 := h.lt h0
    omega

omit [Kraken.Labels] in
/-- One of the blocks besides the set's. -/
theorem mem_besides {b : Blk} (hb : b ∈ Lx) : b ∈ strB t t.fullList ++ (setBlk ctrl t ++ Lx) :=
  List.mem_append_right _ (List.mem_append_right _ hb)

/-- Fewer words. -/
theorem Hs.sub (h : Hs rt S σ0 tb R m0 d σ ctrl t Lx ex m) (hs : ∀ q ∈ ex', q ∈ ex) :
    Hs rt S σ0 tb R m0 d σ ctrl t Lx ex' m :=
  ⟨h.cr.withFr (h.cr.fr.sub fun q hq ↦ by
    rw [List.mem_append] at hq ⊢
    exact hq.imp (hs q) id), h.tab, h.ok⟩

/-- One more word. -/
theorem Hs.add (h : Hs rt S σ0 tb R m0 d σ ctrl t Lx ex m) {o : Nat} {x : BitVec 64}
    (hw : WordAt m.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 o) 8 x.toNat) :
    Hs rt S σ0 tb R m0 d σ ctrl t Lx ((o, x) :: ex) m := ⟨h.cr.withFr (h.cr.fr.add hw), h.tab, h.ok⟩

/-- The blocks in another order. -/
theorem Hs.perm (h : Hs rt S σ0 tb R m0 d σ ctrl t Lx ex m) (hL : Lx.Perm Lx') :
    Hs rt S σ0 tb R m0 d σ ctrl t Lx' ex m :=
  ⟨⟨h.cr.body.leak (tk := []) ((hL.append_left _).append_left _), h.cr.fr, h.cr.rnd⟩, h.tab, h.ok⟩

/-- A word of the frame. -/
theorem Hs.word (h : Hs rt S σ0 tb R m0 d σ ctrl t Lx ex m) {o : Nat} {x : BitVec 64} (hq : (o, x) ∈ ex) :
    WordAt m.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 o) 8 x.toNat :=
  h.cr.fr.saved (o, x) (List.mem_append_left _ (List.mem_append_left _ hq))

/-- A word of the frame, as a walk loads it. -/
theorem Hs.load (h : Hs rt S σ0 tb R m0 d σ ctrl t Lx ex m) {o : Nat} {x : BitVec 64} (hq : (o, x) ∈ ex)
    {Ws Rs : List Blk} {ret : BitVec 64} : (Sym.load 0 o 8).eval (cenv m0 Ws Rs m ret) = x :=
  h.cr.fr.load (List.mem_append_left _ (List.mem_append_left _ hq))

/-- A word of the set, as a walk loads it. -/
theorem Hs.loadS (h : Hs rt S σ0 tb R m0 d σ ctrl t Lx ex m) {o : Nat} {x : BitVec 64} (hq : (o, x) ∈ sw ctrl t)
    {Ws Rs : List Blk} {ret : BitVec 64} : (Sym.load 0 o 8).eval (cenv m0 Ws Rs m ret) = x :=
  h.cr.fr.load (List.mem_append_left _ (List.mem_append_right _ hq))

/-- A word of the set. -/
theorem Hs.wordS (h : Hs rt S σ0 tb R m0 d σ ctrl t Lx ex m) {o v : Nat} (hq : (o, BitVec.ofNat 64 v) ∈ sw ctrl t)
    (hv : v < 2 ^ 64) : WordAt m.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 o) 8 v := by
  have h1 := h.cr.fr.saved (o, BitVec.ofNat 64 v) (List.mem_append_left _ (List.mem_append_right _ hq))
  rw [nlit hv] at h1
  exact h1

/-- **The set in the frame**, as the contracts take it. -/
theorem Hs.setIn (h : Hs rt S σ0 tb R m0 d σ ctrl t Lx ex m) : SetIn m.dmem (setAddr m0) ctrl t := by
  obtain ⟨n1, n2, n3⟩ := h.small
  have w1 : WordAt m.dmem (setAddr m0) 8 ctrl.toNat :=
    h.cr.fr.saved (328, ctrl) (List.mem_append_left _ (List.mem_append_right _ (.head _)))
  have v2 : WordAt m.dmem (setAddr m0 + 8#64) 8 t.mask := by
    rw [addr_add]
    exact h.wordS (o := 336) (.tail _ (.head _)) (Nat.lt_trans n1 (by decide))
  have v3 : WordAt m.dmem (setAddr m0 + 16#64) 8 t.growth := by
    rw [addr_add]
    exact h.wordS (o := 344) (.tail _ (.tail _ (.head _))) n2
  have v4 : WordAt m.dmem (setAddr m0 + 24#64) 8 t.items := by
    rw [addr_add]
    exact h.wordS (o := 352) (.tail _ (.tail _ (.tail _ (.head _)))) n3
  refine { ptr := w1, mask := v2, growth := v3, items := v4, tab := fun h0 ↦
    { ptr := w1, mask := v2, growth := v3, items := v4, align := (h.tab h0).2, ctrlBytes := ?_, elems := ?_ } }
  · intro j hj
    have := (h.tab h0).1.ctrlB j (by unfold ctrlLen at hj; omega)
    rwa [← addr_add, ← ctrl_eq] at this
  · intro i hi hf
    have := (h.tab h0).1.elems i (by omega) hf
    rwa [← bucket_base (by omega), ← ctrl_eq] at this

theorem Hs.held (h : Hs rt S σ0 tb R m0 8 σ ctrl t Lx ex m) : SetHeld rt S σ0 tb R m0 Lx ex m :=
  ⟨σ, ctrl, t, h.cr.withFr (h.cr.fr.sub fun _ hq ↦ List.mem_append_left _ hq), h.setIn, h.ok⟩

theorem Hs.of_in (hC : Cr rt S σ0 tb R m0 d σ (strB t t.fullList ++ (setBlk ctrl t ++ Lx)) ex m)
    (hin : SetIn m.dmem (setAddr m0) ctrl t) (hok : SetOk t) : Hs rt S σ0 tb R m0 d σ ctrl t Lx ex m := by
  have w : ∀ {o v : Nat}, WordAt m.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 o) 8 v →
      WordAt m.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 o) 8 (BitVec.ofNat 64 v).toNat := fun hw ↦ by
    rw [nlit (word_lt hw)]
    exact hw
  have w2 := hin.mask
  have w3 := hin.growth
  have w4 := hin.items
  rw [addr_add] at w2 w3 w4
  refine ⟨hC.withFr ((((hC.fr.add (w w4)).add (w w3)).add (w w2)).add (o := 328) (x := ctrl)
    hin.ptr |>.sub fun q hq ↦ ?_), fun h0 ↦ ⟨tabMem_of_at (hin.tab h0), (hin.tab h0).align⟩, hok⟩
  exact List.mem_append.mpr (List.mem_append.mp hq).symm

theorem Hs.of_held (h : SetHeld rt S σ0 tb R m0 Lx ex m) : ∃ σ ctrl t, Hs rt S σ0 tb R m0 8 σ ctrl t Lx ex m :=
  let ⟨σ, ctrl, t, hC, hin, hok⟩ := h
  ⟨σ, ctrl, t, .of_in hC hin hok⟩

/-! ## The blocks -/

/-- Two of the function's blocks have no byte in common. -/
theorem blk_disj {L' : List Blk} (h : Cr rt S σ0 tb R m0 d σ L ex m) {b b' : Blk} (hL : L.Perm (b :: L'))
    (hb : b' ∈ L') : Apart b.1 b.2 b'.1 b'.2 := by
  obtain ⟨J, hJ⟩ := h.body.live
  have hd := h.body.at_.2.1.2.1
  unfold LiveDisjoint at hd
  replace hd := ((hJ.trans (hL.append_right _)).pairwise_iff (R := fun x y : Blk ↦ Apart x.1 x.2 y.1 y.2)
    fun h ↦ Or.symm h).mp hd
  exact (List.pairwise_cons.mp (List.pairwise_append.mp hd).1).1 b' hb

/-- A byte of one of the function's blocks is in no other. -/
theorem blk_not {L' : List Blk} (h : Cr rt S σ0 tb R m0 d σ L ex m) {b : Blk} (hL : L.Perm (b :: L')) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) : ¬ InBlks L' p := fun ⟨_, hb', hp'⟩ ↦
  not_inRange_of_apart (h.blkRd (hL.mem_iff.mpr List.mem_cons_self)).2
    (h.blkRd (hL.mem_iff.mpr (List.mem_cons_of_mem _ hb'))).2 (blk_disj h hL hb') hp hp'

/-- The table's block and the others. -/
theorem Hs.permT (h : Hs rt S σ0 tb R m0 d σ ctrl t Lx ex m) (h0 : t.mask ≠ 0) :
    (strB t t.fullList ++ (setBlk ctrl t ++ Lx)).Perm
      (tabBlk (oldAt ctrl t) (t.mask + 1) :: (strB t t.fullList ++ Lx)) := by
  rw [(h.tbl h0).setBlk_eq]
  exact List.perm_middle

/-! ## The frame -/

/-- A range of the frame is the function's to write. -/
theorem frame_ok (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) {a n : Nat} (h : a + n ≤ fsz) {p : BitVec 64}
    (hp : InRange (HashSet.fr fsz m0 + BitVec.ofNat 64 a) n p) : WrC S tb m0 p ∧ ¬ Stat p := by
  obtain ⟨i, hi, rfl⟩ := inRange_off hp
  have h1 := he.stk.1
  have hfz : fsz = 832 := rfl
  refine he.scr_ok ((scratch_iff h1).mpr ?_)
  rw [addr_add, fr_off he.stk hS (by omega)]
  omega

/-- A range of the frame that misses the kept words. -/
theorem frame_miss' (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) {os : List Nat} {a n : Nat} (hn : 0 < n)
    (ha : a + n ≤ fsz + 8) (h : missOk os [(0, a, a + n)] = true) :
    ∀ o ∈ os, ∀ i < 8, ¬ InRange (HashSet.fr fsz m0 + BitVec.ofNat 64 a) n
      (HashSet.fr fsz m0 + BitVec.ofNat 64 (o + i)) := fun o ho i hi ↦ by
  have hfz : fsz = 832 := rfl
  have h1 : (decide (o ≤ fsz) && ((false || decide (a + n ≤ o) || decide (o + 8 ≤ a)) && true)) = true :=
    List.all_eq_true.mp h o ho
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.false_or, Bool.and_true, decide_eq_true_eq] at h1
  exact frame_miss he.stk hS hn ha (by omega) (by omega)

/-- A slot at a multiple of 16. -/
theorem frAl_ok (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) {o : Nat} (ho : o < fsz + 8) (h8 : o % 16 = 8)
    {Ws Rs : List Blk} {ret : BitVec 64} :
    ((frAl o).1.eval (cenv m0 Ws Rs m ret)).toNat < (frAl o).2 := by
  have h1 := he.stk.1
  have h2 := he.call.2.2
  have hfz : fsz = 832 := rfl
  show ((Sym.bin .and .W64 (.ptr 0 (o : Int)) (.lit 15)).eval (cenv m0 Ws Rs m ret)).toNat < 1
  rw [Sym.eval, eval_ptr (sz := fsz + 8) rfl o]
  simp only [BinOp.apply, low_W64, ext_W64, Sym.eval]
  rw [BitVec.toNat_and, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    fr_off he.stk hS ho]
  omega

/-- A buffer's bytes, of a block that may be missing. -/
theorem buf_rd (h : Cr rt S σ0 tb R m0 d σ L ex m) {p : BitVec 64} {n cap : Nat} (hb : ∀ b ∈ bufBlk p cap, b ∈ L)
    (hn : n ≤ cap) : Rd m.dmem p n := by
  by_cases h0 : cap = 0
  · obtain rfl : n = 0 := by omega
    exact ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero i), Nat.le_of_lt p.isLt⟩
  · exact (h.blkRd (hb _ (by rw [bufBlk, ite_eq_right h0]; exact List.mem_singleton_self _))).take hn

end

/-! ## A walk's leaf -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {tb ctrl : BitVec 64} {t : SetTab} {R L Lx : List Blk}
  {m0 m : MachineData} {ex ex' : List (Nat × BitVec 64)} {k : Nat} {Ws Rs : List Blk} {ret : BitVec 64} {lf : Leaf}
  {st : MachineState}

theorem leaf_regs (h : CrLeaf rt S σ0 tb R m0 σ L ex (cenv m0 Ws Rs m ret) k lf st) (rs : List Reg64)
    (hk : keepsAll rs lf.S = true) : ∀ r ∈ rs, reg st.data r = reg m r := fun r hr ↦
  h.hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp hk r hr))

theorem leaf_conds {env : Env} (h : CrLeaf rt S σ0 tb R m0 σ L ex env k lf st) (cs : List (SBool × Bool))
    (e : lf.conds = cs) : CondsOk env cs := e ▸ h.hc

/-- A word of a region that a leaf writes. -/
theorem leaf_wordR (h : CrLeaf rt S σ0 tb R m0 σ L ex (cenv m0 Ws Rs m ret) k lf st) {r o sz : Nat} {b : BitVec 64}
    (hb : (cenv m0 Ws Rs m ret).regions[r]? = some (b, sz)) (v : Sym) {x : BitVec 64}
    (hw : ∀ i < 8, findWrite r (o + i) lf.S.mem = some (v, i)) (e : v.eval (cenv m0 Ws Rs m ret) = x)
    (ho : o + 8 ≤ sz) : WordAt st.data.dmem (b + BitVec.ofNat 64 o) 8 x.toNat := by
  have h1 := word_written h.hm (r := r) (o := o) (n := 8) (b := b) (sz := sz) hb ho (v := v) hw
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  rwa [e] at h1

/-- A word of the frame that a leaf writes. -/
theorem leaf_word (h : CrLeaf rt S σ0 tb R m0 σ L ex (cenv m0 Ws Rs m ret) k lf st) {o : Nat} (v : Sym) {x : BitVec 64}
    (hw : ∀ i < 8, findWrite 0 (o + i) lf.S.mem = some (v, i)) (e : v.eval (cenv m0 Ws Rs m ret) = x)
    (ho : o + 8 ≤ 840) : WordAt st.data.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 o) 8 x.toNat :=
  leaf_wordR h rfl v hw e ho

/-- A word of the frame that a leaf leaves alone. -/
theorem leaf_kept (h : CrLeaf rt S σ0 tb R m0 σ L ex (cenv m0 Ws Rs m ret) k lf st) {o v : Nat}
    (hw : ∀ i < 8, findWrite 0 (o + i) lf.S.mem = none) (ho : o + 8 ≤ 840)
    (hv : WordAt m.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 o) 8 v) :
    WordAt st.data.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 o) 8 v := hv.of_agree fun i hi ↦ by
  rw [addr_add, h.hm.mem 0 (HashSet.fr fsz m0) 840 rfl (o + i) (by omega), memByte, hw i hi]
  rfl

/-- **A leaf's state**, of a walk that writes the frame only. -/
theorem Hs.leaf (h : Hs rt S σ0 tb R m0 8 σ ctrl t Lx ex m) (he : Ent rt S σ0 tb m0)
    (hl : CrLeaf rt S σ0 tb R m0 σ (strB t t.fullList ++ (setBlk ctrl t ++ Lx)) (ex' ++ sw ctrl t)
      (cenv m0 [] Rs m ret) k lf st) (d : Nat) (hd : lf.S.reg .rsp = some (.ptr 0 (d : Int))) :
    Hs rt S σ0 tb R m0 d σ ctrl t Lx ex' st.data :=
  ⟨hl.cr d hd, fun h0 ↦ ⟨(h.tab h0).1.agree (hl.keeps he h.cr (h.mem h0)), (h.tab h0).2⟩, h.ok⟩

end

/-! ## A call -/

section
variable [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ0 σ σ' : RtState} {tb ctrl : BitVec 64} {t : SetTab}
  {R Lx Lx' tk gv : List Blk} {m0 m1 m2 : MachineData} {ex ex' : List (Nat × BitVec 64)} {G : BitVec 64 → Prop}


/-- **A call** that takes the blocks `tk` of `Lx` and gives `gv`: its writes `G` miss the kept words and are the
function's, or in the blocks `Lx`. -/
theorem Hs.call (h : Hs rt S σ0 tb R m0 0 σ ctrl t Lx ex m1) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (e : Eff rt S' σ σ' G tk gv m1 m2) (hr : rspOf m2 = rspOf m1 + 8#64) (hL : Lx.Perm (tk ++ Lx'))
    (hG : ∀ p, G p → (WrC S tb m0 p ∧ ¬ Stat p) ∨ InBlks Lx p) (hsub : ∀ q ∈ ex', q ∈ ex) {os : List Nat}
    (hos : ex'.map (·.1) = os) (hks : (offs os).all (fun o ↦ decide (8 ≤ o) && decide (o ≤ fsz)) = true)
    (hGf : ∀ o ∈ offs os, ∀ i < 8, ¬ G (HashSet.fr fsz m0 + BitVec.ofNat 64 (o + i))) :
    Hs rt S σ0 tb R m0 8 σ' ctrl t (gv ++ Lx') ex' m2 := by
  have hP : (strB t t.fullList ++ (setBlk ctrl t ++ Lx)).Perm
      (tk ++ (strB t t.fullList ++ (setBlk ctrl t ++ Lx'))) :=
    ((hL.append_left _).append_left _).trans (((List.perm_append_comm_assoc _ _ _).append_left _).trans
      (List.perm_append_comm_assoc _ _ _))
  have hP' : (gv ++ (strB t t.fullList ++ (setBlk ctrl t ++ Lx'))).Perm
      (strB t t.fullList ++ (setBlk ctrl t ++ (gv ++ Lx'))) :=
    (List.perm_append_comm_assoc _ _ _).trans ((List.perm_append_comm_assoc _ _ _).append_left _)
  have hk : kept (ex' ++ sw ctrl t) = offs os := by
    rw [kept, List.map_append, hos]
    rfl
  have hC := h.cr.call he hS e hr hP (fun p hp ↦ (hG p hp).imp id fun ⟨b, hb, hb'⟩ ↦
    ⟨b, mem_besides hb, hb'⟩) (ex' := ex' ++ sw ctrl t) (fun q hq ↦ by
    rw [List.mem_append] at hq ⊢
    exact hq.imp (hsub q) id) (by rw [hk]; exact hks) (by rw [hk]; exact hGf)
  refine ⟨⟨hC.body.leak (tk := []) hP', hC.fr, hC.rnd⟩, fun h0 ↦ ⟨(h.tab h0).1.agree fun o ho ↦ ?_, (h.tab h0).2⟩, h.ok⟩
  have hin := inRange_at (h.cr.blkRd (h.mem h0)).2 (show o < (tabBlk (oldAt ctrl t) (t.mask + 1)).2 from ho)
  refine h.cr.call_keeps he hS e hP (b := tabBlk (oldAt ctrl t) (t.mask + 1)) ?_ hin fun hg ↦ ?_
  · rw [(h.tbl h0).setBlk_eq]
    exact List.mem_append_right _ List.mem_cons_self
  · rcases hG _ hg with hg | ⟨b, hb, hg⟩
    · exact (he.wr.1 _ hg.1).2 (h.cr.body.zone _ ⟨_, h.mem h0, hin⟩)
    · exact blk_not h.cr (h.permT h0) hin ⟨b, List.mem_append_right _ hb, hg⟩

/-- **A call without an effect.** -/
theorem Hs.quiet (h : Hs rt S σ0 tb R m0 0 σ ctrl t Lx ex m1) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (e : Eff rt S' σ σ' NoG [] [] m1 m2) (hr : rspOf m2 = rspOf m1 + 8#64) {os : List Nat}
    (hos : ex.map (·.1) = os) (hks : (offs os).all (fun o ↦ decide (8 ≤ o) && decide (o ≤ fsz)) = true) :
    Hs rt S σ0 tb R m0 8 σ' ctrl t Lx ex m2 :=
  h.call he hS e hr (Lx' := Lx) (.refl _) (fun _ h ↦ h.elim) (fun _ h ↦ h) hos hks fun _ _ _ _ h ↦ h

end

section
variable [Host] {rt : Runtime} {S S' k : Nat} {σ0 σ : RtState} {tb ctrl : BitVec 64} {t : SetTab}
  {R Lx Lx' : List Blk} {m0 : MachineData} {ex ex' : List (Nat × BitVec 64)} {st : MachineState}

/-- **A walk that writes the frame only**: `Rs` are the ranges it reads besides. -/
theorem Hs.step {cuts : List Nat} {i j : Nat} {sizes ro : List Nat} {labs : List (Label × Nat)} {kn : List Write}
    {al : List (Sym × Nat × Int)} {bd : List (Sym × Nat)} {lv : List Leaf} (hp : NativeRustcX64.Placed code k)
    (hw : run code jumpTargets cuts i (wst sizes ro [(.rsp, .ptr 0 8)] labs kn al bd) = some lv)
    (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) (h : Hs rt S σ0 tb R m0 8 σ ctrl t Lx ex st.data) (Rs : List Blk)
    (hpc : st.pc = Host.addrOf (k + i)) (hj : retsTo j lv = true) (hro : ro = List.range' 1 Rs.length)
    (hsz : RegionsOk sizes ((HashSet.fr fsz m0, fsz + 8) :: Rs)) (hwin : ∀ r ∈ Rs, Win S m0 st.data r)
    (hl : AllOf (fun p ↦ (cenv m0 [] Rs st.data (Host.addrOf (k + j)).toBitVec).base p.2 =
      (Kraken.Labels.label! p.1).toBitVec) labs)
    (hk : ∀ w ∈ kn, ∀ i < w.n, st.data.dmem.get? ((cenv m0 [] Rs st.data
      (Host.addrOf (k + j)).toBitVec).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (cenv m0 [] Rs st.data (Host.addrOf (k + j)).toBitVec)) i))
    (ha : AllOf (fun p ↦ p.1.eval (cenv m0 [] Rs st.data (Host.addrOf (k + j)).toBitVec) =
      (cenv m0 [] Rs st.data (Host.addrOf (k + j)).toBitVec).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    (hb : AllOf (fun p ↦ (p.1.eval (cenv m0 [] Rs st.data (Host.addrOf (k + j)).toBitVec)).toNat < p.2) bd)
    (lim : List (Nat × Nat × Nat)) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true)
    (hlo : limOk fsz [] lim = true) (hsub : ∀ q ∈ ex', q ∈ ex) {os : List Nat} (hos : ex'.map (·.1) = os)
    (hms : missOk (offs os) lim = true) {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', CrLeaf rt S σ0 tb R m0 σ (strB t t.fullList ++ (setBlk ctrl t ++ Lx))
      (ex' ++ sw ctrl t) (cenv m0 [] Rs st.data (Host.addrOf (k + j)).toBitVec) k lf st' →
        Eventually (step1 Host.exe) Q st') lv) : Eventually (step1 Host.exe) Q st :=
  Cr.step hp hw he hS h.cr [] Rs hpc hj hro hsz hwin .nil (fun _ h ↦ nomatch h) ⟨h.cr.fr.rsp, trivial⟩ hl hk ha hb lim
    hlim hlo (fun q hq ↦ by
      rw [List.mem_append] at hq ⊢
      exact hq.imp (hsub q) id) (missOk_os hos hms) (fun _ h ↦ nomatch h) cont

/-- **`free`** of one of the blocks besides the set's. -/
theorem Hs.free (h : Hs rt S σ0 tb R m0 0 σ ctrl t Lx ex st.data) (hf : FreeSpec rt S') (he : Ent rt S σ0 tb m0)
    (hS : fsz + S' ≤ S) {j : Nat} (hpc : st.pc = Kraken.label! "free" ∧ retOf st.data = Host.addrOf (k + j))
    {p : BitVec 64} {n : Nat} (hdi : reg st.data .rdi = p) (hL : Lx.Perm ([(p, n)] ++ Lx')) {os : List Nat}
    (hos : ex.map (·.1) = os) (hks : (offs os).all (fun o ↦ decide (8 ≤ o) && decide (o ≤ fsz)) = true) :
    Eventually (step1 Host.exe) (Ret rt S k σ0 tb R m0 ctrl t Lx' ex j st.data) st := by
  refine (h.cr.free hf he hS hpc hdi (n := n) (L' := strB t t.fullList ++ (setBlk ctrl t ++ Lx'))
    (((hL.append_left _).append_left _).trans (((List.perm_append_comm_assoc _ _ _).append_left _).trans
      (List.perm_append_comm_assoc _ _ _))) (keptOk_os hos hks)).mono fun st' ⟨⟨g1, σ', hC⟩, g2, g3⟩ ↦
    ⟨g1, ⟨σ', hC, fun h0 ↦ ⟨(h.tab h0).1.agree fun o ho ↦ ?_, (h.tab h0).2⟩, h.ok⟩, g2,
      fun b hb p hp ↦ g3 b (mem_besides hb) p hp⟩
  refine g3 (tabBlk (oldAt ctrl t) (t.mask + 1)) ?_ _ (inRange_at (h.cr.blkRd (h.mem h0)).2 ho)
  rw [(h.tbl h0).setBlk_eq]
  exact List.mem_append_right _ List.mem_cons_self

end

end

end ProverAsm.Runtime.Topo.PerfCores.Siblings
