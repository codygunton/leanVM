module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.DWalk
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.DFacts
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.Memmove
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.Entry

/-!
# A level of the descent (`DStep`)

From `DC L`, the walk at `L` entries (`DWalk`): each leaf is one of the five kinds (`leafOk`):
the key found (`PG`), a child (`DN i`, then the child's descent `DC`), a non-full leaf's insert at
its end (`PG`) or after its keys' `memmove` (`LM1 i`), a full leaf's `malloc` for its split
(`SA i`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

/-! ## The leaves' kinds -/

theorem leafOk_cases {L : Nat} {lf : Leaf} (h : leafOk L lf = true) :
    okI L lf = true ∨ ∃ i < 12, okF L i lf = true ∨ okN L i lf = true ∨ okM L i lf = true ∨
      okS L i lf = true := by
  simp only [leafOk, Bool.or_eq_true, List.any_eq_true, List.mem_range] at h
  rcases h with h | ⟨i, hi, ((h | h) | h) | h⟩
  · exact .inl h
  · exact .inr ⟨i, hi, .inl h⟩
  · exact .inr ⟨i, hi, .inr (.inl h)⟩
  · exact .inr ⟨i, hi, .inr (.inr (.inl h))⟩
  · exact .inr ⟨i, hi, .inr (.inr (.inr h))⟩

theorem okF_spec {L i : Nat} {lf : Leaf} (h : okF L i lf = true) :
    lf.stop = .at PG.i ∧ i < L ∧ edgeOk2 (σF i) (DC L) PG 11 lf.S [(0, 0, fsz)] = true ∧
      writesWithin lf.S [(0, 0, fsz)] = true ∧
      ((DC L).dirty ++ [(0, 0, fsz)]).all (covered (σF i) [] (DC L) PG) = true := by
  simp only [okF, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at h
  exact h

theorem okN_spec {L i : Nat} {lf : Leaf} (h : okN L i lf = true) :
    lf.stop = .at (DN i).i ∧ (hcond, false) ∈ lf.conds ∧ i ≤ L ∧
      edgeOk2 σN (DC L) (DN i) 11 lf.S [] = true ∧ writesWithin lf.S [] = true ∧
      (DC L).dirty.all (covered σN [] (DC L) (DN i)) = true := by
  simp only [okN, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc,
    List.contains_iff_mem] at h
  exact h

theorem okI_spec {L : Nat} {lf : Leaf} (h : okI L lf = true) :
    lf.stop = .at PG.i ∧ (hcond, true) ∈ lf.conds ∧ L < 11 ∧
      edgeOk2 (σI L) (DC L) PG 11 lf.S (limI L) = true ∧ writesWithin lf.S (limI L) = true ∧
      insWrites L L lf.S = true ∧
      ((DC L).dirty ++ [(0, 0, fsz)]).all (covered (σI L) [] (DC L) PG) = true := by
  simp only [okI, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc,
    List.contains_iff_mem] at h
  exact h

theorem okM_spec {L i : Nat} {lf : Leaf} (h : okM L i lf = true) :
    lf.stop = .call "memmove" (LM1 i).i ∧ (hcond, true) ∈ lf.conds ∧ i < L ∧ L < 11 ∧
      callOk2 (σM L i) [] [] (DC L) (LM1 i) 12 lf.S [(0, 0, fsz)] (climM L i) [] = true ∧
      writesWithin lf.S [(0, 0, fsz)] = true ∧
      lf.S.reg .rdi = some (.ptr 11 ((16 + 8 * i : Nat) : Int)) ∧
      lf.S.reg .rsi = some (.ptr 11 ((8 + 8 * i : Nat) : Int)) ∧
      lf.S.reg .rdx = some (.lit (8 * (L - i))) ∧ lf.S.reg .rsp = some (.ptr 0 0) ∧
      ((DC L).dirty ++ [(0, 0, fsz)]).all (covered (σM L i) [] (DC L) (LM1 i)) = true := by
  simp only [okM, mmArgs, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc,
    List.contains_iff_mem] at h
  exact h

theorem okS_spec {L i : Nat} {lf : Leaf} (h : okS L i lf = true) :
    lf.stop = .call "malloc" (SA i).i ∧ (hcond, true) ∈ lf.conds ∧ L = 11 ∧ i ≤ 11 ∧
      callOk2 [] [(.rax, 81)] [] (DC L) (SA i) 12 lf.S [(0, 0, fsz)] [] [] = true ∧
      writesWithin lf.S [(0, 0, fsz)] = true ∧
      lf.S.reg .rdi = some (.lit 368) ∧ lf.S.reg .rsp = some (.ptr 0 0) ∧
      ((DC L).dirty ++ [(0, 0, fsz)]).all (covered [] [81] (DC L) (SA i)) = true := by
  simp only [okS, mallocArgs, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc,
    List.contains_iff_mem] at h
  exact h

section
variable [Host]

/-- The descent's calls return where its leaves say. -/
theorem retOk_of {L : Nat} {lf : Leaf} (h : leafOk L lf = true) {k : Nat} {g : Nat → BitVec 64}
    {d : MachineData} : lf.stop.RetOk ((DC L).envAt k g d) k := by
  rcases leafOk_cases h with h | ⟨i, -, h | h | h | h⟩
  · rw [(okI_spec h).1]; trivial
  · rw [(okF_spec h).1]; trivial
  · rw [(okN_spec h).1]; trivial
  · obtain ⟨hs, -, -, hL, -⟩ := okM_spec h
    rw [hs]
    show (Host.addrOf (k + (DC L).ret)).toBitVec = (Host.addrOf (k + (LM1 i).i)).toBitVec
    rw [DC_lt hL]
    rfl
  · obtain ⟨hs, -, rfl, -⟩ := okS_spec h
    rw [hs]
    rfl

end

/-- The height left is `0`: the walk's condition. -/
theorem hcond_eval [Host] {c : Cut2} {k : Nat} {g : Nat → BitVec 64} {d : MachineData}
    {b : Bool} (h : hcond.eval (c.envAt k g d) = b) : decide ((g 83).toNat < 1) = b := by
  have : hcond.eval (c.envAt k g d) = CmpOp.apply .ult .W64 (g 83) (BitVec.ofNat 64 1) := rfl
  rw [this, Chunk.ult64] at h
  exact h

/-- A substitution whose keys `K` miss the loop's ghosts keeps them. -/
theorem lookup_none_of {σ : List (Nat × Sym)} {K : List Nat} (hK : σ.map Prod.fst = K)
    (hd : ∀ j ∈ loopGhosts, j ∉ K) : ∀ j ∈ loopGhosts, σ.lookup j = none := by
  subst hK
  intro j hj
  have h := hd j hj
  clear hd hj
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    obtain ⟨k, v⟩ := q
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.lookup, beq_false_of_ne h.1]
    exact ih h.2

/-! ## The child's load -/

section
variable [Kraken.Labels] (rt : Runtime) (r : Run)

/-- **At the child's load** (`DN i`): the node `n` (`80`) at height `83` plus one, internal, its
`i`th edge the child's. -/
def PDN (cj w i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ns n, PBase rt r cj w ns [] g d ∧ Links ns (g 69) (g 70).toNat ∧ entries ns = (g 71).toNat ∧
    (∀ m ∈ ns, m.At d.dmem) ∧ n ∈ ns ∧ n.a = g 80 ∧ n.h = (g 83).toNat + 1 ∧ i < n.edges.length

end

theorem dnOk_spec {i : Nat} {lf : Leaf} (h : dnOk i lf = true) :
    lf.stop = .at label_143Offset ∧ edgeOk2 (σDN i) (DN i) (DC 0) 11 lf.S [] = true ∧
      edgeOk2 (σDN i) (DN i) (DC 11) 11 lf.S [] = true ∧ writesWithin lf.S [] = true ∧
      (DN i).dirty.all (covered (σDN i) [] (DN i) (DC 0)) = true ∧
      (DN i).dirty.all (covered (σDN i) [] (DN i) (DC 11)) = true := by
  simp only [dnOk, Bool.and_eq_true, beq_iff_eq, and_assoc] at h
  exact h

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **The child's load** (`DN i` to the descent at the child). -/
theorem dn_step (hr : r.Ok rt S) (hS : fsz ≤ S) {cj w i : Nat} (hi : i ≤ 11) {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S (DN i) (PDN rt r cj w i) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ L', r.In S (DC L')
      (fun g' d ↦ PD rt r cj w L' g' d ∧ (g' 83).toNat = (g 83).toNat) st') st := by
  obtain ⟨lv, hw⟩ := walkN_some i hi
  have hok := walkN_ok i hi lv hw
  obtain ⟨ns, n, hB, hl, he, hat, hn, hna, hnh, hie⟩ := hA.p
  have hrt := hB.1.2.2.2.2.2.2.2.2.2.2.2
  let env := (DN i).envAt r.k g st.data
  have hb11 : env.regions[11]? = some (g 80, 464) := rfl
  obtain ⟨-, hEdges⟩ := (hat n hn).2.2.2.2.2.2 (by omega)
  obtain ⟨c, hc, hca, -, -, hch⟩ := hl.down n hn i hie
  have hu : UsizeAt env.mem0 (g 80 + BitVec.ofNat 64 (368 + 8 * i)) n.edges[i].toNat := by
    have := hEdges i hie
    rw [← hna]
    exact this
  have hld : env.load 11 (368 + 8 * i) 8 = c.a := by
    rw [load_usize hb11 hu, BitVec.ofNat_toNat, BitVec.setWidth_eq, hca]
  refine walk_cases hr.1 hw hA.wf (fun lf hlf => by
      rw [(dnOk_spec (List.all_eq_true.mp hok lf hlf)).1]; trivial) hA.pc hA.m
    fun lf hlf st' ⟨hm, _, hpc⟩ => ?_
  obtain ⟨hstop, hok0, hok11, hww, hcov0, hcov11⟩ := dnOk_spec (List.all_eq_true.mp hok lf hlf)
  rw [hstop] at hpc
  let g' := gOf (σDN i) env
  have e80 : g' 80 = c.a := hld
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  obtain ⟨hB', hat'⟩ := pbase_leaf hr hS hA rfl hm (.inr rfl) hww hB hat
  have hgl : ∀ j ∈ loopGhosts, g' j = g j := fun j hj => Coll.gOf_none (by
    simp only [loopGhosts, blkGhosts, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> rfl)
  have hP : PD rt r cj w c.vals.length g' st'.data ∧ (g' 83).toNat = (g 83).toNat := by
    refine ⟨⟨ns, c, pbase_of_ghosts hgl hB', ?_, ?_, hat', hc, e80.symm, ?_, rfl⟩, rfl⟩
    · rw [hgl 69 (by decide), hgl 70 (by decide)]; exact hl
    · rw [hgl 71 (by decide)]; exact he
    · show c.h = (g 83).toNat
      omega
  have hfr : ∀ B : Cut2, B.rs.length = 12 → 11 ∈ B.born →
      (∀ j < 11, (B.regions g')[j]? = ((DN i).regions g)[j]?) →
      (B.regions g')[11]? = some (g' 80, 368) → Fresh2 r.m0 st'.data (Out r.σ0 S r.m0) B g' 11 :=
    fun B hlen hborn hbase h11 => Coll.fresh_blk hr.2 hS hA (baseOk_DN i) hlen hborn hbase hrt
      (node_nb hc) (o := 0) (n := 368) (by simp only; exact size_ge c) (by decide)
      (by rw [h11, e80, BitVec.add_zero]) hk
  rcases Nat.lt_or_ge c.vals.length 11 with hlt | hge
  · refine .done _ ⟨c.vals.length, ?_⟩
    rw [DC_lt hlt]
    exact ⟨g', hA.next (B := DC 0) hm hpc (σ := σDN i) (p := 11) (lim := []) hok0
      (hfr _ rfl (List.mem_singleton_self _) (fun j hj => by interval_cases j <;> rfl) rfl)
      nofun nofun
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov0
        (by rwa [List.append_nil] at h))) .inr) hP⟩
  · refine .done _ ⟨c.vals.length, ?_⟩
    rw [DC_ge hge]
    exact ⟨g', hA.next (B := DC 11) hm hpc (σ := σDN i) (p := 11) (lim := []) hok11
      (hfr _ rfl (List.mem_singleton_self _) (fun j hj => by interval_cases j <;> rfl) rfl)
      nofun nofun
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov11
        (by rwa [List.append_nil] at h))) .inr) hP⟩

/-! ## A level of the descent -/

/-- **A level of the descent.** -/
theorem dStep (hS : fsz ≤ S) {Sc : Nat} (hSc : Sc + fsz ≤ S) (hmal : MallocSpec rt Sc)
    (hmm : MemmoveSpec rt Sc) : DStep rt S := by
  intro r hr cj w L h g st hA
  obtain ⟨⟨ns, n, hB, hl, he, hat, hn, hna, hnh, hL⟩, h83⟩ := hA.p
  have hnat := hat n hn
  have hL11 : L ≤ 11 := hL ▸ hnat.1
  obtain ⟨lv, hw⟩ := walk_some L hL11
  have hok := walk_ok L hL11 lv hw
  have hrt := hB.1.2.2.2.2.2.2.2.2.2.2.2
  let env := (DC L).envAt r.k g st.data
  have hb11 : env.regions[11]? = some (g 80, 368) := rfl
  have hmS : Match env (SD L) st.data := hA.m.withKnownBytes fun t ht => by
    rw [Env.base_eq hb11]
    show st.data.dmem.get? (g 80 + BitVec.ofNat 64 (362 + t)) =
      some (byteOf (BitVec.ofNat 64 L) t)
    rw [← hna, ← Repr.addr_add, ProverAsm.Bus.X64.byteOf_ofNat (by omega)]
    have := WordAt.byte hnat.2.1 ht
    simp only [off] at this
    rw [hL] at this
    exact this
  have hxN := node_nb (r := r) (cj := cj) (ex := []) (g := g) (d := st.data) hn
  have hk0 : ∀ {st' : MachineState} {Sy : SState}, Match env Sy st'.data →
      Kept st.data.dmem st'.data.dmem := fun hm => hm.kept_ro hA.wf
  -- the calls' regions past the base: the node's bytes
  have hextD : ∀ q b m, 11 ≤ q → ((DC L).regions g)[q]? = some (b, m) → ∀ i < m,
      InRegions (flatBlocks ns ++ []) (b + BitVec.ofNat 64 i) := by
    intro q b m hq hb t ht
    have hq12 : q < 12 := regions_lt (B := (DC L).toCut) hb
    obtain rfl : q = 11 := by omega
    have hb' : some (g 80, 368) = some (b, m) := hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    have hsz2 : n.size ≤ 464 := by unfold FNode.size; split <;> omega
    exact ⟨(n.a, n.size), List.mem_append_left _ (node_mem_flat hn), by
      rw [← hna]; exact ProverAsm.Bus.X64.BTree.inRange_off
        (by show t < n.size; have := size_ge n; omega) (by show n.size < 2 ^ 64; omega)⟩
  refine walk_cases hr.1 hw hA.wf (fun lf hlf => retOk_of (List.all_eq_true.mp hok lf hlf)) hA.pc
    hmS fun lf hlf st' ⟨hm, hc, hpc⟩ => ?_
  have hgl : ∀ σ : List (Nat × Sym), (∀ j ∈ loopGhosts, σ.lookup j = none) →
      ∀ j ∈ loopGhosts, gOf σ env j = g j := fun σ h j hj => Coll.gOf_none (h j hj)
  rcases leafOk_cases (List.all_eq_true.mp hok lf hlf) with hI | ⟨i, hi12, hF | hN | hM | hS'⟩
  · -- a leaf's insert at its end
    obtain ⟨hstop, hcnd, hL11', hedge, hww, hwr, hcov⟩ := okI_spec hI
    rw [hstop] at hpc
    have hh0 : n.h = 0 := by
      have hc0 := hcond_eval (mem_of_allOf hc hcnd)
      rw [hnh]; simpa using hc0
    have hins : n.AtIns st.data.dmem L true true := by
      rw [← hL]; exact atIns_of_at hnat hh0 (by omega) true true
    exact .done _ (.inl (.inr (entry_step (A := DC L) (i := L) (len := .lit (L + 1)) hr hS hA
      (baseOk_DC L) (rs_DC L) rfl (fun j hj => by interval_cases j <;> rfl) hB hl he
      (fun m hmn _ => hat m hmn) hn hna (by omega) (by omega) hins hm hpc hedge hww hwr
      (congrArg (fun k => BitVec.ofNat 64 (k + 1)) hL.symm) hcov)))
  · -- the key found at `i`
    obtain ⟨hstop, hiL, hedge, hww, hcov⟩ := okF_spec hF
    rw [hstop] at hpc
    let g' := gOf (σF i) env
    have e80 : g' 80 = g 80 := by
      have := eval_ptr (env := env) hb11 0
      rw [BitVec.add_zero] at this
      exact this
    have e85 : g' 85 = g 80 + BitVec.ofNat 64 (96 + 24 * i) := eval_ptr hb11 (96 + 24 * i)
    have e79 : g' 79 = BitVec.ofNat 64 i := rfl
    have hi11 : i ≤ 10 := by omega
    obtain ⟨hB', hat'⟩ := pbase_leaf hr hS hA rfl hm (.inl rfl) hww hB hat
    have hg : ∀ j ∈ loopGhosts, g' j = g j :=
      hgl (σF i) (lookup_none_of (K := [79, 80, 85]) rfl (by decide))
    obtain ⟨hP, hlo, hvo⟩ := ploop_of hB' hl he hat'
    have hil : i < n.vals.length := by omega
    have h79 : (g' 79).toNat = i := (congrArg BitVec.toNat e79).trans (toNat_small (by omega))
    have hPG : PPG rt r cj w g' st'.data :=
      ⟨ns, n, n.vals[i], Chunk.ploop_ghosts hg hP, hlo, hvo, hn, hna.trans e80.symm,
        (congrArg (fun k => n.vals[k]?) h79).trans (List.getElem?_eq_getElem hil),
        e85.trans (congrArg₂ (· + ·) e80.symm
          (congrArg (fun k => BitVec.ofNat 64 (96 + 24 * k)) h79.symm))⟩
    refine .done _ (.inl (.inr ⟨g', hA.next (B := PG) hm hpc (σ := σF i) (p := 11)
      (lim := [(0, 0, fsz)]) hedge ?_ (fun q hq => ?_) nofun
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov h)) .inr)
      hPG⟩))
    · refine Coll.fresh_blk hr.2 hS hA (baseOk_DC L) (B := PG) rfl (by decide)
        (fun j hj => by interval_cases j <;> rfl) hrt hxN (o := 96 + 24 * i) (n := 24)
        (by have := size_ge n; simp only; omega) (by decide) ?_ (hk0 hm)
      show some (g' 85, 24) = _
      rw [e85, hna]
    · change q ∈ [(entS, 11, (-96 : Int))] at hq
      rw [List.mem_singleton] at hq
      subst hq
      show BinOp.apply .add .W64 (g' 80) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g' 79)
        (BinOp.apply .mul .W64 (g' 79) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) =
        (PG.envAt r.k g' st'.data).base 11 + BitVec.ofInt 64 (-96)
      rw [Env.base_eq (env := PG.envAt r.k g' st'.data) (b := g' 85) (n := 24) rfl, e85, e80, e79]
      exact ent_alias (g 80) i
  · -- a child
    obtain ⟨hstop, hcnd, hiL, hedge, hww, hcov⟩ := okN_spec hN
    rw [hstop] at hpc
    have hc0 := hcond_eval (mem_of_allOf hc hcnd)
    have hh : 1 ≤ (g 83).toNat := Nat.one_le_iff_ne_zero.mpr (by simpa using hc0)
    obtain ⟨hel, -⟩ := hnat.2.2.2.2.2.2 (by omega)
    have hsz : n.size = 464 := by unfold FNode.size; simp only [show n.h ≠ 0 by omega, ↓reduceIte]
    let g' := gOf σN env
    have e83 : (g' 83).toNat = (g 83).toNat - 1 := by
      show (BinOp.apply .sub .W64 (g 83) (BitVec.ofNat 64 1)).toNat = _
      rw [Chunk.sub64, toNat_sub_ofNat hh]
    obtain ⟨hB', hat'⟩ := pbase_leaf hr hS hA rfl hm (.inr rfl) hww hB hat
    have hg : ∀ j ∈ loopGhosts, g' j = g j := hgl σN (by decide)
    have hAN : r.At S (DN i) (PDN rt r cj w i) g' st' :=
      hA.next (B := DN i) hm hpc (σ := σN) (p := 11) (lim := []) hedge
        (Coll.fresh_blk hr.2 hS hA (baseOk_DC L) (B := DN i) rfl (List.mem_singleton_self _)
          (fun j hj => by interval_cases j <;> rfl) hrt hxN (o := 0) (n := 464)
          (by simp only; omega) (by decide) (by show some (g 80, 464) = _; rw [hsz, ← hna,
            BitVec.add_zero]) (hk0 hm))
        nofun nofun
        (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov
          (by rwa [List.append_nil] at h))) .inr)
        ⟨ns, n, pbase_of_ghosts hg hB', hl, he, hat', hn, hna,
          (show n.h = (g' 83).toNat + 1 by rw [e83]; omega), by rw [hel]; omega⟩
    refine Eventually.mono (dn_step hr hS (by omega) hAN) fun st2 ⟨L', g2, hA2⟩ =>
      .inr (.inl ⟨L', g2, { hA2 with p := ⟨hA2.p.1, by rw [hA2.p.2, e83]; omega⟩ }⟩)
  · -- a non-full leaf's insert at `i`: the keys' `memmove`
    obtain ⟨hstop, hcnd, hiL, hL11', hokc, hww, hrdi, hrsi, hrdx, hrsp, hcov⟩ := okM_spec hM
    rw [hstop] at hpc
    have hh0 : n.h = 0 := by
      have hc0 := hcond_eval (mem_of_allOf hc hcnd)
      rw [hnh]; simpa using hc0
    have hsz : n.size = 368 := by unfold FNode.size; simp [hh0]
    obtain ⟨-, -, -, -, hlt, -, -⟩ := nb_block hrt hxN
    have hlt' : (g 80).toNat + 368 < 2 ^ 64 := by rw [← hna, ← hsz]; exact hlt
    have hx : ((n.a, n.size) : HeapBlock) ∈ flatBlocks ns ++ [] :=
      List.mem_append_left _ (node_mem_flat hn)
    refine Eventually.mono (memmove_call (A := DC L) (B := LM1 i) (σc := σM L i) (p := 12)
      (P' := PLM1 rt r cj w i) hr hS hSc hmm hA (ex := flatBlocks ns ++ []) hB.1 (rs_DC L)
      (labels_DC L) hextD hm hpc hx (o1 := 16 + 8 * i) (o2 := 8 + 8 * i)
      (n := 8 * (n.vals.length - i)) (by omega) (by show _ ≤ n.size; omega)
      (by show _ ≤ n.size; omega)
      ((hm.regs .rdi _ hrdi).trans (by rw [eval_ptr hb11, hna]))
      ((hm.regs .rsi _ hrsi).trans (by rw [eval_ptr hb11, hna]))
      (by
        rw [show reg st'.data .rdx = _ from hm.regs .rdx _ hrdx]
        show (BitVec.ofNat 64 (8 * (L - i))).toNat = _
        rw [toNat_small (i := 8 * (L - i)) (by omega), hL])
      hrsp hww hokc
      (fun t ht => by
        show InLim env [(11, 16 + 8 * i, 16 + 8 * L)] (n.a + BitVec.ofNat 64 (16 + 8 * i + t))
        rw [hna]
        exact inLim_one_of hb11 hlt' (by omega) (by omega) (by omega))
      (fun a ha => by
        obtain ⟨t, -, ht, rfl⟩ := inLim_one (lo := 16 + 8 * i) (hi := 16 + 8 * L) hb11 hlt'
          (by omega) ha
        exact ⟨(n.a, n.size), hx, by
          rw [← hna]; exact ProverAsm.Bus.X64.BTree.inRange_off (by show t < n.size; omega)
            (by show n.size < 2 ^ 64; omega)⟩)
      hcov (Nat.le_of_eq rfl) rfl rfl fun d2 hb2 hdst hoth hxk => ?_)
      fun st2 hA2 => .inr (.inr (.inl ⟨i, _, hA2⟩))
    have hg : ∀ j ∈ loopGhosts, gC (σM L i) [] [] env d2 j = g j := by
      intro j hj
      simp only [loopGhosts, blkGhosts, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> rfl
    have hins : n.AtIns d2.dmem i true false :=
      atIns_keys (atIns_ff hnat hh0 (by omega) i) (by omega) (fun t ht => hdst t ht)
        fun t ht hno => hxk t (by show t < n.size; omega) (by omega)
    refine ⟨ns, n, pbase_of_ghosts hg ⟨hb2, hB.2⟩,
      (by rw [hg 69 (by decide), hg 70 (by decide)]; exact hl),
      (by rw [hg 71 (by decide)]; exact he),
      fun m hmn hma => (hat m hmn).congr fun b hb => ?_, hn, hna.trans rfl, by omega, hins, ?_, ?_⟩
    · rw [List.mem_singleton] at hb
      subst hb
      exact hoth _ (List.mem_append_left _ (node_mem_flat hmn))
        fun he' => hma (congrArg Prod.fst he')
    · show (BitVec.ofNat 64 L).toNat = _
      rw [toNat_small (i := L) (by omega), hL]
    · show (BitVec.ofNat 64 (8 * (L - i))).toNat = _
      rw [toNat_small (i := 8 * (L - i)) (by omega), hL]
  · -- a full leaf: `malloc(368)` for its split
    obtain ⟨hstop, hcnd, rfl, hi11, hokc, hww, hrdi, hrsp, hcov⟩ := okS_spec hS'
    rw [hstop] at hpc
    have hc0 := hcond_eval (mem_of_allOf hc hcnd)
    have hh : (g 83).toNat = 0 := by simpa using hc0
    refine Eventually.mono (malloc_call (A := DC 11) (B := SA i) (σc := []) (j := 81) (p := 12)
      (n := 368) (P' := PSA rt r cj w i) hr hS hSc hmal hA (ex := flatBlocks ns ++ []) hB.1
      (rs_DC 11) (labels_DC 11) hextD hm hpc (by decide) (by decide) hrdi hrsp hww hokc hcov
      (Nat.le_of_eq (show (SA i).rs.length = 12 from rfl)) rfl rfl fun d2 hb2 hag2 => ?_)
      fun st2 hA2 => .inr (.inr (.inr ⟨i, _, hA2⟩))
    · let g' := gC [] [(.rax, 81)] [] env d2
      have hg : ∀ j ∈ loopGhosts, g' j = g j := by
        intro j hj
        simp only [loopGhosts, blkGhosts, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl <;> rfl
      have hB2 : PBase rt r cj w ns (if g' 81 = 0 then [] else [(g' 81, 368)]) g d2 := by
        refine ⟨?_, hB.2⟩
        rw [List.append_nil] at hb2
        exact hb2
      refine ⟨ns, n, pbase_of_ghosts hg hB2, hl, he, fun m hm => (hat m hm).congr fun b hb => ?_, hn,
        hna.trans rfl, by rw [hnh]; exact (show (g 83).toNat = 0 from hh), hL, hi11⟩
      rw [List.mem_singleton] at hb
      subst hb
      exact hag2 _ (List.mem_append_left _ (node_mem_flat hm))

end

end

#guard_axioms dStep

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
