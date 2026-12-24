module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Push
public import ProverAsm.Heavy

/-!
# A key's placement: the descent

`PD sz`: at the descent (`D sz`), the loop's facts with room for a key, the node at hand (region
`11`, ghost `80`) one of the map's, of `sz` bytes, at the height left (`83`). `PLI`: at a leaf's
insert (`LI`), the leaf, the key's index (`79`) at most its length (`85`).

`desc`: from the descent, the key's entry (`PG`, the key found) or a leaf's insert (`LI`), by
induction on the height left; each step a walk of `wD_ok`, its leaves by `leafOkD`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] (rt : Runtime) (r : Run)

/-- **At the descent** (`D sz`): the loop's facts, room for the key; the node at hand `n` one of the
map's, at `g 80`, of `sz` bytes, at the height left `g 83`. -/
def PD (sz cj w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ns n, PLoop rt r cj w ns g d ∧ loW cj < w ∧ (g 71).toNat + 1 ≤ w - loW cj ∧
    VecsOk ns (w - 1 - loW cj) ∧ n ∈ ns ∧ n.a = g 80 ∧ n.h = (g 83).toNat ∧ n.size = sz

/-- **At a leaf's insert** (`LI`): the loop's facts, room for the key; the leaf `n` at `g 80`, the
key's index `g 79` at most its length `g 85`. -/
def PLI (cj w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ns n, PLoop rt r cj w ns g d ∧ loW cj < w ∧ (g 71).toNat + 1 ≤ w - loW cj ∧
    VecsOk ns (w - 1 - loW cj) ∧ n ∈ ns ∧ n.a = g 80 ∧ n.h = 0 ∧
    (g 79).toNat ≤ n.vals.length ∧ (g 85).toNat = n.vals.length

end

/-- **A leaf's insert**: from `LI` to the key's entry (`PG`), the key counted, or a stop entry. -/
def LeafStep [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ r : Run, r.Ok rt S → ∀ cj w, r.Reach S LI (PLI rt r cj w) fun st ↦ AtStop st ∨
    r.In S PG (PPG rt r cj w) st

theorem baseOk_D (sz : Nat) : Coll.BaseOk (D sz) = true := by
  simp [Coll.BaseOk, D, mk, baseRs]

theorem size_cases (n : FNode) : (n.h = 0 ∧ n.size = 368) ∨ (n.h ≠ 0 ∧ n.size = 464) := by
  unfold FNode.size
  by_cases h : n.h = 0
  · exact .inl ⟨h, by simp [h]⟩
  · exact .inr ⟨h, by simp [h]⟩

/-- The key's entry `j`'s offset, as the code computes it from the index. -/
theorem ent_off {j : Nat} (hj : j < 12) :
    (BitVec.ofNat 64 j + BitVec.ofNat 64 j * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 =
      BitVec.ofNat 64 (96 + 24 * j) + BitVec.ofInt 64 (-96) := by
  interval_cases j <;> decide

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- The walk's leaf conditions' head. -/
theorem cond_head {env : Env} {cs : List (SBool × Bool)} {c : SBool × Bool}
    (h : CondsOk env cs) (hc : cs.head? = some c) : c.1.eval env = c.2 := by
  cases cs with
  | nil => cases hc
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq] at hc
    subst hc
    exact h.1

/-- **The descent**: from `D sz`, the key's entry (`PG`) or a leaf's insert (`LI`). -/
theorem desc (hr : r.Ok rt S) (hS : fsz ≤ S) {cj w : Nat} :
    ∀ (h sz : Nat) (g : Nat → BitVec 64) (st : MachineState), (g 83).toNat = h →
      r.At S (D sz) (PD rt r sz cj w) g st → Eventually (step1 Host.exe)
        (fun st' ↦ r.In S PG (PPG rt r cj w) st' ∨ r.In S LI (PLI rt r cj w) st') st := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
  intro sz g st hh hA
  obtain ⟨hp, hpre⟩ := hr
  obtain ⟨ns, n, hP, hlo, h71, hvo, hn, hna, hnh, hnsz⟩ := hA.p
  have hP0 := hP
  obtain ⟨hb, -, -, -, -, -, -, hmap, -, -⟩ := hP0
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hl, hat, -⟩ : Links ns (g 69) (g 70).toNat ∧ (∀ m ∈ ns, m.At st.data.dmem) ∧
      entries ns = (g 71).toNat := by
    rcases hmap with ⟨-, rfl, -⟩ | h
    · cases hn
    · exact h
  have hnat := hat n hn
  have hL : n.vals.length ≤ 11 := hnat.1
  have hsz : sz = 368 ∨ sz = 464 := by
    rcases size_cases n with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact .inl (hnsz.symm.trans h1)
    · exact .inr (hnsz.symm.trans h1)
  let env := (D sz).envAt r.k g st.data
  have hb11 : env.regions[11]? = some (g 80, sz) := rfl
  have hbase11 : env.base 11 = g 80 := Env.base_eq hb11
  -- the node's length, known to the walk
  have hm' : Match env (dS sz n.vals.length) st.data := by
    refine hA.m.withKnownBytes fun i hi => ?_
    have h2 := WordAt.get? hnat.2.1 hi
    show st.data.dmem.get? (env.base 11 + BitVec.ofNat 64 (362 + i)) = _
    rw [hbase11, ← hna, ← Repr.addr_add, show n.a + BitVec.ofNat 64 362 = off n.a 362 from rfl, h2]
    show _ = some (byteOf (BitVec.ofNat 64 n.vals.length) i)
    rw [ProverAsm.Bus.X64.byteOf_ofNat (by omega)]
  obtain ⟨lv, hw, hok⟩ := wD_ok hsz hL
  have hnB : (n.a, n.size) ∈ (g 31, 128 * r.prog.length) ::
      bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ flatBlocks ns :=
    mem_nb_flat (node_mem_flat hn)
  have hgl : ∀ σ : List (Nat × Sym), (∀ j ∈ loopGhosts, σ.lookup j = none) →
      ∀ j ∈ loopGhosts, gOf σ env j = g j := fun σ h j hj => Coll.gOf_none (h j hj)
  refine walk_cases hp hw hA.wf (fun lf hlf => ?_) hA.pc hm' fun lf hlf st' hlh => ?_
  · have hk := List.all_eq_true.mp hok lf hlf
    simp only [leafOkD, Bool.and_eq_true] at hk
    cases hs : lf.stop with
    | «at» i => trivial
    | stuck i => trivial
    | _ => rw [hs] at hk; simp at hk
  obtain ⟨hmS, hconds, hpc⟩ := hlh
  have hk := List.all_eq_true.mp hok lf hlf
  simp only [leafOkD, Bool.and_eq_true] at hk
  obtain ⟨hww, hk⟩ := hk
  have hP' := ploop_leaf ⟨hp, hpre⟩ hS hA rfl hmS (.inr rfl) hww hP
  cases hs : lf.stop with
  | stuck i =>
    exfalso
    rw [hs] at hk
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨rfl, hc⟩ := hk
    have hc1 : CmpOp.apply .ult .W64 (g 83) (BitVec.ofNat 64 1) = false := cond_head hconds hc
    rw [Chunk.ult64, BitVec.toNat_ofNat] at hc1
    have : 1 ≤ (g 83).toNat := by simp at hc1; omega
    rcases size_cases n with ⟨h0, -⟩ | ⟨-, h1⟩
    · omega
    · omega
  | «at» i =>
    rw [hs] at hk hpc
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true,
      List.mem_range] at hk
    rcases hk with ((⟨rfl, x, hx, hedge⟩ | ⟨⟨rfl, rfl⟩, hc⟩) | ⟨⟨rfl, rfl⟩, x, hx, hedge⟩) |
      ⟨⟨rfl, rfl⟩, x, hx, hedge1, hedge2⟩
    · -- the key found at `x`
      have hx12 : x < 12 := by omega
      have hcov := ((cov_D sz (by rcases hsz with rfl | rfl <;> simp) x hx12).1)
      let g' := gOf (σF x) env
      have h80 : g' 80 = g 80 := by
        show env.base 11 + BitVec.ofInt 64 0 = _
        rw [hbase11]; exact BitVec.add_zero _
      have h79 : g' 79 = BitVec.ofNat 64 x := rfl
      have h85 : g' 85 = n.a + BitVec.ofNat 64 (96 + 24 * x) := by
        show env.base 11 + BitVec.ofInt 64 ((96 + 24 * x : Nat) : Int) = _
        rw [hbase11, hna]; rfl
      refine .done _ (.inl ⟨g', hA.next (B := PG) hmS hpc (σ := σF x) (p := 11) (lim := []) hedge
        (Coll.fresh_blk hpre hS hA (baseOk_D sz) rfl (by decide) (fun j hj => by
          interval_cases j <;> rfl) hrt hnB (o := 96 + 24 * x) (n := 24)
          (by rcases size_cases n with ⟨-, h1⟩ | ⟨-, h1⟩ <;> simp only [h1] <;> omega) (by decide)
          (by show some (g' 85, 24) = _; rw [h85]) (hmS.kept_ro hA.wf))
        (fun q hq => ?_) (fun q hq => by cases hq)
        (fun a ha => ?_) ⟨ns, n, n.vals[x], ploop_ghosts (fun j hj => hgl _ (fun j hj => by
          simp only [loopGhosts, blkGhosts, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl <;> rfl) j hj) hP', hlo, hvo,
          ⟨hn, by show n.a = g' 80; rw [h80]; exact hna, ?_, by
            show g' 85 = g' 80 + BitVec.ofNat 64 (96 + 24 * (g' 79).toNat)
            rw [h85, h80, h79, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hna]⟩⟩⟩)
      · change q ∈ [(entS, 11, (-96 : Int))] at hq
        rw [List.mem_singleton] at hq
        subst hq
        show BinOp.apply .add .W64 (g' 80) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g' 79)
          (BinOp.apply .mul .W64 (g' 79) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) =
          (PG.envAt r.k g' st'.data).base 11 + BitVec.ofInt 64 (-96)
        rw [Env.base_eq (b := g' 85) (n := 24) rfl, Chunk.add64, Chunk.mul64, Chunk.add64,
          Chunk.mul64, h80, h79, h85, hna, BitVec.add_assoc, ent_off hx12]
      · rcases ha with ha | ha
        · rw [List.append_nil] at ha
          exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcov ha)
        · exact .inr ha
      · show n.vals[(g' 79).toNat]? = some n.vals[x]
        rw [h79, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact List.getElem?_eq_getElem hx
    · -- an internal node at height `0`: ruled out
      exfalso
      have hc1 : CmpOp.apply .ult .W64 (g 83) (BitVec.ofNat 64 1) = true := cond_head hconds hc
      rw [Chunk.ult64, BitVec.toNat_ofNat] at hc1
      have : (g 83).toNat = 0 := by simp at hc1; omega
      rcases size_cases n with ⟨h0, h1⟩ | ⟨h0, -⟩
      · omega
      · omega
    · -- a leaf's insert at `x`
      have hx12 : x < 12 := by omega
      have hcov := (cov_D 368 (by simp) x hx12).2.1 n.vals.length (by omega)
      have hn0 : n.h = 0 := by
        rcases size_cases n with ⟨h0, -⟩ | ⟨-, h1⟩
        · exact h0
        · omega
      refine .done _ (.inr ⟨_, hA.next (B := LI) hmS hpc (σ := σI x n.vals.length) (p := 12)
        (lim := []) hedge (fresh2_none (by decide)) (fun q hq => by cases hq)
        (fun q hq => by cases hq) (fun a ha => ?_) ⟨ns, n, ploop_ghosts (fun j hj => hgl _ (fun j hj => by
          simp only [loopGhosts, blkGhosts, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl <;> rfl) j hj) hP', hlo, by
            rw [show gOf (σI x n.vals.length) env 71 = g 71 from rfl]; exact h71, hvo, hn,
          by rw [show gOf (σI x n.vals.length) env 80 = g 80 from rfl]; exact hna, hn0, ?_, ?_⟩⟩)
      · rcases ha with ha | ha
        · rw [List.append_nil] at ha
          exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcov ha)
        · exact .inr ha
      · show (BitVec.ofNat 64 x).toNat ≤ _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      · show (BitVec.ofNat 64 n.vals.length).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · -- the edge `x`'s child
      have hx12 : x < 12 := by omega
      have hcovs := cov_D 464 (by simp) x hx12
      have hn1 : n.h ≠ 0 := by
        rcases size_cases n with ⟨-, h1⟩ | ⟨h0, -⟩
        · omega
        · exact h0
      obtain ⟨hel, hed⟩ := hnat.2.2.2.2.2.2 (by omega)
      have hxe : x < n.edges.length := by omega
      obtain ⟨c, hc, hca, hcp, -, hch⟩ := hl.down n hn x hxe
      have hge : 1 ≤ (g 83).toNat := by omega
      let g' := gOf (σC x) env
      have h80 : g' 80 = c.a := by
        show env.load 11 (368 + 8 * x) 8 = _
        rw [load_usize hb11 (v := n.edges[x].toNat) (by rw [← hna]; exact hed x hxe),
          BitVec.ofNat_toNat, BitVec.setWidth_eq, hca]
      have h83 : (g' 83).toNat = (g 83).toNat - 1 := by
        show (BinOp.apply .sub .W64 (g 83) (BitVec.ofNat 64 1)).toNat = _
        rw [Chunk.sub64, toNat_sub_ofNat hge]
      have hedge : edgeOk2 (σC x) (D 464) (D c.size) 11 lf.S [] = true := by
        rcases size_cases c with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1]
        · exact hedge1
        · exact hedge2
      have hcov : (D 464).dirty.all (covered (σC x) [] (D 464) (D c.size)) = true := by
        rcases size_cases c with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1]
        · exact hcovs.2.2.1
        · exact hcovs.2.2.2
      have hcB := mem_nb_flat (s := (g 31, 128 * r.prog.length))
        (bc := bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj) (node_mem_flat hc)
      have hcsz : 0 < c.size := by rcases size_cases c with ⟨-, h1⟩ | ⟨-, h1⟩ <;> omega
      have hA' := hA.next (B := D c.size) (H' := Hp r.σ0 r.m0) hmS hpc (σ := σC x) (p := 11)
        (lim := []) hedge
        (Coll.fresh_blk hpre hS hA (baseOk_D 464) rfl (by simp [D, mk]) (fun j hj => by
          interval_cases j <;> rfl) hrt hcB (o := 0) (n := c.size) (by simp) hcsz
          (by
            show some (g' 80, c.size) = _
            rw [h80, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
          (hmS.kept_ro hA.wf))
        (fun q hq => by cases hq) (fun q hq => by cases hq) (fun a ha => by
          rcases ha with ha | ha
          · rw [List.append_nil] at ha
            exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcov ha)
          · exact .inr ha)
        (P' := PD rt r c.size cj w) ⟨ns, c, ploop_ghosts (fun j hj => hgl _ (fun j hj => by
          simp only [loopGhosts, blkGhosts, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl <;> rfl) j hj) hP', hlo, h71, hvo, hc, h80.symm,
          by rw [h83]; omega, rfl⟩
      exact ih _ (by rw [← hh, h83]; omega) c.size g' st' rfl hA'
  | _ => rw [hs] at hk; simp at hk

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
