module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Descent
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Main
public import ProverX64V3Clmul.Shim.ProgramNew.Iv.Inv
public import ProverAsm.Heavy

/-!
# A key's placement, from a leaf's insert

`place_step_of`: `PlaceStep` (`K` to the key's entry `PG`) from `LeafStep` (`LI` to `PG`) and
`malloc`'s contract; `chunk_step_of_leaf`, W4 from them and `grow_one`'s:

- the map empty (`g 69 = 0`): `malloc(368)` (`K → M0`, `PM0`), a null block to
  `handle_alloc_error` (a stop entry, an allocation failure), else the new root (`M0 → MB`, `PMB`),
  its words written, the key its only entry (`MB → PG`, `root1`);
- else the descent from the root (`K → D`, then `desc`) to the key found (`PG`) or a leaf's insert
  (`LI`, then `LeafStep`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeOn)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Statement.RawVec (GrowOneSpecFor)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] (rt : Runtime) (r : Run)

/-- **The loop's facts, the map empty**, the function holding the extra blocks `ex`. -/
def PE (ex : List HeapBlock) (cj w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BlkG rt r cj ex g d ∧ cj < nBlk r.prog.length ∧
    g 67 = BitVec.ofNat 64 (16 * r.prog.length - 2 ^ 14 * (cj + 1)) ∧
    g 72 = g 31 + BitVec.ofNat 64 (8 * hiW r.prog.length cj) ∧
    loW cj < w ∧ w ≤ hiW r.prog.length cj ∧ g 74 = g 31 + BitVec.ofNat 64 (8 * w) ∧ g 71 = 0

/-- **After the empty map's `malloc(368)`** (`M0`): the block returned (`81`) held, if any. -/
def PM0 (cj w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PE rt r (if g 81 = 0 then [] else [(g 81, 368)]) cj w g d

/-- **The new root's block** (`MB`): not null, held. -/
def PMB (cj w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 81 ≠ 0 ∧ PE rt r [(g 81, 368)] cj w g d

end

/-- **The map with one node**, a leaf at `a` holding the key `k` with an empty `Vec`. -/
def root1 (a : BitVec 64) (k : Nat) : FNode := ⟨a, 0, 0, 0, [(k, 0, 2, 0)], []⟩

theorem flatBlocks_root1 (a : BitVec 64) (k : Nat) : flatBlocks [root1 a k] = [(a, 368)] := by
  simp [flatBlocks, FNode.blocks, FNode.size, FNode.vblocks, root1, vecBlock]

theorem links_root1 {a : BitVec 64} (ha : a ≠ 0) (k : Nat) : Links [root1 a k] a 0 where
  nodup := List.nodup_singleton _
  hroot := ⟨_, List.mem_singleton_self _, rfl, rfl, rfl⟩
  ne0 n hn := by rw [List.mem_singleton] at hn; subst hn; exact ha
  top n hn _ := by rw [List.mem_singleton] at hn; subst hn; rfl
  up n hn hp := by rw [List.mem_singleton] at hn; subst hn; exact absurd rfl hp
  down m hm j hj := by rw [List.mem_singleton] at hm; subst hm; simp [root1] at hj

/-- A two-byte word of a region the leaf's writes give. -/
theorem word2_at [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m)
    {r : Nat} {b : BitVec 64} {n o v : Nat} (hb : env.regions[r]? = some (b, n))
    (hoff : o + 2 ≤ n) (hv : v < 2 ^ 16)
    (hw : ∀ t < 2, findWrite r (o + t) Sy.mem = some (.lit v, t)) :
    WordAt m.dmem (off b o) 2 v := by
  refine ProverAsm.Runtime.wordAt_of_digits (by omega) fun i hi => ?_
  rw [Repr.addr_add, hm.mem r b n hb (o + i) (by omega)]
  unfold memByte
  rw [hw i hi]
  show some (byteOf (BitVec.ofNat 64 v) i) = _
  rw [ProverAsm.Bus.X64.byteOf_ofNat (by omega)]

/-- A `usize` of a region the leaf's writes give. -/
theorem usize_at [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m)
    {r : Nat} {b : BitVec 64} {n o : Nat} {v : Sym} (hb : env.regions[r]? = some (b, n))
    (hoff : o + 8 ≤ n) (hw : ∀ t < 8, findWrite r (o + t) Sy.mem = some (v, t)) :
    UsizeAt m.dmem (off b o) (v.eval env).toNat :=
  ProverAsm.Bus.X64.usizeAt_of_bytes (ProverAsm.Bus.X64.word_at hm hb hoff hw)

theorem add_ofNat_zero (a : BitVec 64) : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- The empty map at `K`: the loop's facts without the map. -/
theorem pE_of_pLoop {cj w : Nat} {ns : List FNode} {g : Nat → BitVec 64} {d : MachineData}
    (h : PLoop rt r cj w ns g d) (hlo : loW cj < w) (h69 : g 69 = 0) :
    ns = [] ∧ PE rt r [] cj w g d := by
  obtain ⟨hb, hcj, h67, h72, -, hhi, h74, hmap, -, -⟩ := h
  rcases hmap with ⟨-, rfl, hl0⟩ | ⟨hl, -, -⟩
  · exact ⟨rfl, hb, hcj, h67, h72, hlo, hhi, h74, BitVec.eq_of_toNat_eq (by simpa using hl0)⟩
  · obtain ⟨x, hx, hxa, -, -⟩ := hl.hroot
    exact absurd (hxa.trans h69) (hl.ne0 x hx)

/-- **The new root** (`MB` to `PG`): its words written, the map the one node holding the key. -/
theorem mb_step (hr : r.Ok rt S) (hS : fsz ≤ S) {cj w : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S MB (PMB rt r cj w) g st) :
    Eventually (step1 Host.exe) (r.In S PG (PPG rt r cj w)) st := by
  obtain ⟨hp, hpre⟩ := hr
  obtain ⟨h81, hb, hcj, h67, h72, hlo, hhi, h74, h71⟩ := hA.p
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  have hrt0 := hrt
  obtain ⟨-, σ, hrtσ, -, -, -, ⟨hnd, how⟩, hnf, -⟩ := hrt0
  let x : HeapBlock := (g 81, 368)
  have hxB : x ∈ (g 31, 128 * r.prog.length) ::
      bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ [x] :=
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hxL := (how x hxB).2.1
  obtain ⟨-, hxW, -, -, -, hxlt⟩ := hrtσ.2.1.1.2.2 x hxL
  let env := MB.envAt r.k g st.data
  have hb11 : env.regions[11]? = some (g 81, 368) := rfl
  have hbase11 : env.base 11 = g 81 := Env.base_eq hb11
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wMB ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' hlf => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hlf
  obtain ⟨w0, w8, w96, w104, w112, w362⟩ := wMB_w
  let lim : List (Nat × Nat × Nat) := [(0, 0, fsz), (11, 0, 368)]
  have hso : SameOutside st.data.dmem st'.data.dmem (InLim env lim) :=
    hm.sameOutside_within hA.wf ww_MB
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  -- the writes: the frame on the stack, the root's bytes in its block
  have hlimB : ∀ a, InLim env lim a → scratchRet r.m0 S a ∨ InRegions [x] a := by
    rintro a ⟨q, hq, b, sz, hbq, h1, h2⟩
    simp only [lim, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl (Coll.lim0_scratch hpre hS hA rfl ⟨_, List.mem_singleton_self _, b, sz, hbq, h1, h2⟩)
    · rw [hb11, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact .inr ⟨x, List.mem_singleton_self _, (inRange_iff hxW).mpr ⟨by simp only at h1; omega,
        by simp only at h2; omega⟩⟩
  have hW : ∀ y ∈ [x], y ∈ (g 31, 128 * r.prog.length) ::
      bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ [x] := by
    intro y hy; rw [List.mem_singleton] at hy; subst hy; exact hxB
  have hrt' := Coll.RtIn.write hpre hrt hso hk hm.df fun a ha => (hlimB a ha).imp id fun ⟨y, hy, hin⟩ =>
    ⟨y, hW y hy, hin⟩
  have hagB : AgreeOn ((g 31, 128 * r.prog.length) ::
      bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj) st.data.dmem st'.data.dmem := by
    intro y hy t ht
    refine agree_other hpre hrt hW hso hlimB (List.mem_append_left _ hy) (fun hyW => ?_) y
      (List.mem_singleton_self _) t ht
    rw [List.mem_singleton] at hyW
    subst hyW
    exact (List.nodup_append.mp hnd).2.2 _ hy _ (List.mem_singleton_self _) rfl
  -- the root's words
  let g' := gOf σMP env
  have hg81 : g' 69 = g 81 := by
    show env.base 11 + BitVec.ofInt 64 0 = _; rw [hbase11]; exact BitVec.add_zero _
  have hg80 : g' 80 = g 81 := hg81
  have hg85 : g' 85 = g 81 + BitVec.ofNat 64 96 := by
    show env.base 11 + BitVec.ofInt 64 96 = _; rw [hbase11]; rfl
  have hg71 : g' 71 = BitVec.ofNat 64 1 := by
    show BinOp.apply .add .W64 (g 71) (BitVec.ofNat 64 1) = _; rw [Chunk.add64, h71]; rfl
  let n0 := root1 (g 81) (g 78).toNat
  have hn0 : n0.At st'.data.dmem := by
    have u0 := usize_at hm hb11 (o := 0) (by omega) w0
    refine ⟨by simp [n0, root1], ?_, ?_, fun h => absurd rfl h, fun i hi => ?_, fun _ => rfl,
      fun h => absurd h (by simp [n0, root1])⟩
    · exact word2_at hm hb11 (o := 362) (v := 1) (by omega) (by decide) w362
    · have : UsizeAt st'.data.dmem (off (g 81) 0) 0 := u0
      have e : off (g 81) 0 = g 81 := add_ofNat_zero _
      rw [e] at this
      exact this
    · simp only [n0, root1, List.length_singleton, Nat.lt_one_iff] at hi
      subst hi
      refine ⟨usize_at hm hb11 (by omega) w8, usize_at hm hb11 (o := 96) (by omega) w96,
        usize_at hm hb11 (by omega) w104, usize_at hm hb11 (o := 112) (by omega) w112,
        Nat.le_refl 0, by show (0 : Nat) < 2 ^ 63; decide⟩
  have hmap : MapAt st'.data.dmem (g' 69) (g' 70).toNat (g' 71).toNat [n0] := by
    refine .inr ⟨?_, fun n hn => by rw [List.mem_singleton] at hn; subst hn; exact hn0, ?_⟩
    · rw [hg81, show (g' 70).toNat = 0 from rfl]; exact links_root1 h81 _
    · rw [hg71]; rfl
  have hbk : BlkG rt r cj (flatBlocks [n0]) g' st'.data := by
    rw [flatBlocks_root1]
    exact blkG_ghosts (fun j hj => by
      simp only [blkGhosts, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (blkG_of hb hagB hrt')
  have hgh : ∀ j ∈ [31, 67, 72, 74], g' j = g j := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> rfl
  have hvo0 : ∀ L, VecsOk [n0] L := by
    intro L n hn v hv
    rw [List.mem_singleton] at hn
    subst hn
    simp only [n0, root1, List.mem_singleton] at hv
    subst hv
    exact ⟨Nat.zero_le _, by show (0 : Nat) ≤ 2 ^ 15; decide⟩
  refine .done _ ⟨g', hA.next (B := PG) hm hpc (σ := σMP) (p := 11) (lim := lim) ok_MP
    (Coll.fresh_blk hpre hS hA rfl rfl (by decide) (fun j hj => by interval_cases j <;> rfl) hrt hxB
      (o := 96) (n := 24) (by simp [x]) (by decide)
      (by show some (g' 85, 24) = _; rw [hg85]) hk)
    (fun q hq => ?_) (fun q hq => by cases hq) (fun a ha => ?_)
    ⟨[n0], n0, ((g 78).toNat, 0, 2, 0), ⟨hbk, hcj, h67, h72, Nat.le_of_lt hlo, hhi, h74, hmap,
      by show (g' 71).toNat ≤ _; rw [hg71]; simp only [BitVec.toNat_ofNat]; omega, hvo0 _⟩, hlo,
      hvo0 _, List.mem_singleton_self _, hg80.symm, rfl,
      by show g' 85 = g' 80 + BitVec.ofNat 64 (96 + 24 * (g' 79).toNat); rw [hg85, hg80]; rfl⟩⟩
  · change q ∈ [(entS, 11, (-96 : Int))] at hq
    rw [List.mem_singleton] at hq
    subst hq
    show BinOp.apply .add .W64 (g' 80) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g' 79)
      (BinOp.apply .mul .W64 (g' 79) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) =
      (PG.envAt r.k g' st'.data).base 11 + BitVec.ofInt 64 (-96)
    rw [Env.base_eq (b := g' 85) (n := 24) rfl, Chunk.add64, Chunk.mul64, Chunk.add64, Chunk.mul64,
      hg80, hg85, show g' 79 = BitVec.ofNat 64 0 from rfl, BitVec.add_assoc,
      ent_off (j := 0) (by decide)]
  · rcases ha with ha | ha
    · rcases inLim_append.mp ha with ha | ⟨q, hq, b, sz, hbq, h1, h2⟩
      · exact .inl (covered_all (ex := []) (fun _ _ => rfl) cov_MP (inLim_append.mpr (.inl ha)))
      · simp only [lim, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact .inl (covered_all (ex := []) (fun _ _ => rfl) cov_MP
            (inLim_append.mpr (.inr ⟨_, List.mem_singleton_self _, b, sz, hbq, h1, h2⟩)))
        · rw [hb11, Option.some.injEq, Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          have hW' : (g 81).toNat + 368 ≤ 2 ^ 64 := hxW
          obtain ⟨t, ht, rfl⟩ := addr_of_range (b := g 81) (n := 368) (a := a)
            (by simp only at h1; omega) (by simp only at h2; omega)
          exact .inr ((how x hxB).2.2 t ht)
    · exact .inr ha

/-- `PE` in memory a leaf writing the frame alone left. -/
theorem pE_leaf (hr : r.Ok rt S) (hS : fsz ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S c P g st) (hc0 : c.rs[0]? = some (17, fsz + 8)) {Sy : SState} {d' : MachineData}
    (hm : Match (c.envAt r.k g st.data) Sy d') {lim : List (Nat × Nat × Nat)}
    (hlim : lim = [(0, 0, fsz)] ∨ lim = []) (hw : writesWithin Sy lim = true)
    {ex : List HeapBlock} {cj w : Nat} {g' : Nat → BitVec 64} (h : PE rt r ex cj w g' st.data) :
    PE rt r ex cj w g' d' := by
  obtain ⟨hs, hk, hdf⟩ := leaf_mem hr hS hA hc0 hm hlim hw
  obtain ⟨hb, rest⟩ := h
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨Coll.blkG_congr hb (Coll.RtIn.agree hr.2 hrt hs fun _ h => h)
    (Coll.RtIn.stack hr.2 hrt hs hk hdf fun _ h => h), rest⟩

/-- `PE` for new ghosts that agree on the loop's. -/
theorem pE_ghosts {ex : List HeapBlock} {cj w : Nat} {g g' : Nat → BitVec 64} {d : MachineData}
    (hg : ∀ j ∈ loopGhosts, g' j = g j) (h : PE rt r ex cj w g d) : PE rt r ex cj w g' d := by
  have e : ∀ j, j ∈ loopGhosts → g' j = g j := hg
  obtain ⟨hb, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨blkG_ghosts (fun j hj => e j (List.mem_append_left _ hj)) hb, h1, ?_, ?_, h4, h5, ?_, ?_⟩
  · rw [e 67 (by decide)]; exact h2
  · rw [e 72 (by decide), e 31 (by decide)]; exact h3
  · rw [e 74 (by decide), e 31 (by decide)]; exact h6
  · rw [e 71 (by decide)]; exact h7

/-- **After the empty map's `malloc`** (`M0`): a null block to `handle_alloc_error` (a stop entry,
an allocation failure), else the new root (`MB`) and the key's entry. -/
theorem m0_step (hr : r.Ok rt S) (hS : fsz ≤ S) {cj w : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S M0 (PM0 rt r cj w) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ r.In S PG (PPG rt r cj w) st') st := by
  obtain ⟨hp, hpre⟩ := hr
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wM0 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- a null block: `handle_alloc_error`
    refine (At2.stop_leaf hA (Iv.region0 (by decide)) (by decide) hm m0_conds
      (d := label_329Offset) (fun _ hpc h8 hmap => stop_call hp w329 (fun lf hlf => by
        simp only [List.mem_singleton] at hlf
        subst hlf
        exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap) hpc).mono fun _ h => .inl h
  · -- the block: the new root
    have hc1 := cond_head hc rfl
    have h81 : g 81 ≠ 0 := fun h => by
      simp [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, h] at hc1
    have hP : PE rt r [(g 81, 368)] cj w g st.data := by
      have := hA.p
      simp only [PM0, h81, ↓reduceIte] at this
      exact this
    have hrt := hP.1.2.2.2.2.2.2.2.2.2.2.2
    let g' := gOf [] (M0.envAt r.k g st.data)
    refine (mb_step ⟨hp, hpre⟩ hS (hA.next (B := MB) hm hpc (σ := []) (p := 11) (lim := [])
      ok_M0B (Coll.fresh_blk hpre hS hA (by simp [Coll.BaseOk, M0, mk, baseRs]) rfl
        (by simp [MB, mk]) (fun j hj => by interval_cases j <;> rfl) hrt
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))
        (o := 0) (n := 368) le_rfl (by decide)
        (by show some (g' 81, 368) = _; rw [add_ofNat_zero]; rfl) (hm.kept_ro hA.wf))
      (fun q hq => by cases hq) (fun q hq => by cases hq) (fun a ha => by
        rcases ha with ha | ha
        · rw [List.append_nil] at ha
          exact .inl (covered_all (ex := []) (fun _ _ => rfl) cov_M0B ha)
        · exact .inr ha)
      (P' := PMB rt r cj w) ⟨h81, pE_leaf ⟨hp, hpre⟩ hS hA rfl hm (.inr rfl) ww_M0 hP⟩)).mono
      fun _ h => .inr h

/-- **The placement**: from `K` to the key's entry (`PG`), from a leaf's insert (`LeafStep`) and
`malloc`'s contract. -/
theorem place_step_of {Sc : Nat} (hleaf : LeafStep rt S) (hmal : MallocSpec rt Sc) (hS : fsz ≤ S)
    (hSc : Sc + fsz ≤ S) : PlaceStep rt S := by
  intro r hr cj w g st hA
  obtain ⟨hp, hpre⟩ := hr
  obtain ⟨ns, hP, hlo, h71, hvo⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wK ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the map empty: `malloc(368)`
    have hc1 := cond_head hc rfl
    have h69 : g 69 = 0 := by
      simpa [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply] using hc1
    have hP1 := ploop_leaf ⟨hp, hpre⟩ hS hA rfl hm (.inl rfl) ww_K0 hP
    obtain ⟨-, hE⟩ := pE_of_pLoop hP1 hlo h69
    have hb1 := hE.1
    obtain ⟨hdf1, σ1, hB1⟩ := hb1.2.2.2.2.2.2.2.2.2.2.2
    have hk0 : Kept r.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hrsp := Iv.rsp_call hA (by decide +kernel) hm rspK
    have hN : (reg st1.data .rdi).toNat = 368 := by
      rw [show reg st1.data .rdi = BitVec.ofNat 64 368 from hm.regs .rdi (.lit 368) rdiK]; rfl
    have hPc : RtPre rt Sc σ1 st1.data ∧ 0 < (reg st1.data .rdi).toNat ∧ st1.data.df = false :=
      ⟨rtPre_call hpre hSc hB1.1 hk0 hrsp, by rw [hN]; decide, hdf1⟩
    refine Eventually.bind (At2.call (B := M0) (P' := PM0 rt r cj w) (H' := Hp r.σ0 r.m0) hA hm hpc
      (hmal σ1) hPc rfl (σ := σKM) (res := [(.rax, 81)]) (resM := []) (p := 11) (lim := limF)
      (clim := []) (cp := [])
      (Rc := fun a => σ1.own a ∨ scratch st1.data Sc a ∨ False ∨ (st1.data.dmem.get? a).isNone)
      ok_KM ?_) fun st2 hA2 => m0_step ⟨hp, hpre⟩ hS hA2
    rintro st2 ⟨⟨σ2, hal⟩, hdf2⟩
    have hpost := hal.1
    let g' := gC σKM [(.rax, 81)] [] (K.envAt r.k g st.data) st2.data
    have hgh : ∀ j ∈ loopGhosts, g' j = g j := fun j hj => by
      simp only [loopGhosts, blkGhosts, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> rfl
    have hag : AgreeOn ((g 31, 128 * r.prog.length) ::
        bytecodeBlocks st1.data.dmem (nBlk r.prog.length) (g 65).toNat cj) st1.data.dmem
        st2.data.dmem := fun y hy => Iv.live_kept_post hpre hSc hB1.1 hB1.2.2.2.2.2.1 hrsp hpost
      (hB1.2.2.2.2.1.2 y (by rw [List.append_nil]; exact hy)).2.1 fun _ _ h => h
    refine ⟨Iv.rt_callEff hpre hSc hA (by decide +kernel) (by decide +kernel) hm hrsp hB1.1 hpost
      (fun _ h => h.elim), (fun c hc => by cases hc), fresh2_none (by decide),
      (fun q hq => by cases hq), (fun q hq => by cases hq),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 81)] []) (gC_gok _ _ _ _ _)
        cov_KM h)) (fun h => .inr (.inl h)), ?_⟩
    obtain ⟨-, hcj, h67, h72, hlo', hhi, h74, h71'⟩ := hE
    rcases hal.2 with ⟨h0, hl⟩ | ⟨h0, hH, -, hl⟩
    · have e : g' 81 = 0 := h0
      have hB2 := Iv.RtB.null hpre hSc hB1 hk0 hrsp hpost hl
      show PE rt r (if g' 81 = 0 then [] else [(g' 81, 368)]) cj w g' st2.data
      simp only [e, ↓reduceIte]
      exact pE_ghosts hgh ⟨blkG_of hb1 hag ⟨hdf2, σ2, hB2⟩, hcj, h67, h72, hlo', hhi, h74, h71'⟩
    · have e : g' 81 ≠ 0 := h0
      rw [hN] at hH hl
      have hB2 := (Iv.RtB.alloc hpre hSc hB1 hk0 hrsp hpost hH (by decide) hl).1
      rw [List.append_nil] at hB2
      show PE rt r (if g' 81 = 0 then [] else [(g' 81, 368)]) cj w g' st2.data
      simp only [e, ↓reduceIte]
      exact pE_ghosts hgh ⟨blkG_of (ex' := [(g' 81, 368)]) hb1 hag ⟨hdf2, σ2, hB2⟩, hcj, h67,
        h72, hlo', hhi, h74, h71'⟩
  · -- the descent from the root
    have hc1 := cond_head hc rfl
    have hP1 := ploop_leaf ⟨hp, hpre⟩ hS hA rfl hm (.inl rfl) ww_K1 hP
    have h69 : g 69 ≠ 0 := fun h => by
      simp [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, h] at hc1
    have hP0 := hP
    obtain ⟨hb, -, -, -, -, -, -, hmap, -, -⟩ := hP0
    have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨hl, -, -⟩ : Links ns (g 69) (g 70).toNat ∧ (∀ m ∈ ns, m.At st.data.dmem) ∧
        entries ns = (g 71).toNat := by
      rcases hmap with ⟨h0, -, -⟩ | h
      · exact absurd h0 h69
      · exact h
    obtain ⟨n, hn, hna, hnh, -⟩ := hl.hroot
    let g' := gOf σKD (K.envAt r.k g st.data)
    have h80 : g' 80 = n.a := hna.symm
    have hedge : edgeOk2 σKD K (D n.size) 11 wK.S1 limF = true := by
      rcases size_cases n with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1]
      · exact ok_KDL
      · exact ok_KDI
    have hcov : (K.dirty ++ limF).all (covered σKD [] K (D n.size)) = true := by
      rcases size_cases n with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1]
      · exact cov_KD.1
      · exact cov_KD.2
    have hnB := mem_nb_flat (s := (g 31, 128 * r.prog.length))
      (bc := bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj) (node_mem_flat hn)
    have hsz0 : 0 < n.size := by rcases size_cases n with ⟨-, h1⟩ | ⟨-, h1⟩ <;> omega
    have hA' := hA.next (B := D n.size) (H' := Hp r.σ0 r.m0) hm hpc (σ := σKD) (p := 11)
      (lim := limF) hedge
      (Coll.fresh_blk hpre hS hA (by simp [Coll.BaseOk, K, mk, baseRs]) rfl (by simp [D, mk])
        (fun j hj => by interval_cases j <;> rfl) hrt hnB (o := 0) (n := n.size) (by simp) hsz0
        (by show some (g' 80, n.size) = _; rw [h80, add_ofNat_zero]) (hm.kept_ro hA.wf))
      (fun q hq => by cases hq) (fun q hq => by cases hq) (fun a ha => by
        rcases ha with ha | ha
        · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcov ha)
        · exact .inr ha)
      (P' := PD rt r n.size cj w) ⟨ns, n, ploop_ghosts (fun j hj => by
          simp only [loopGhosts, blkGhosts, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl <;> rfl) hP1, hlo, h71, hvo, hn, h80.symm, hnh, rfl⟩
    refine Eventually.bind (desc ⟨hp, hpre⟩ hS _ n.size g' st1 rfl hA') fun st2 h => ?_
    rcases h with h | ⟨g2, hA2⟩
    · exact .done _ (.inr h)
    · exact hleaf r ⟨hp, hpre⟩ cj w g2 st2 hA2

/-- **W4 from a leaf's insert**, `malloc`'s and `grow_one`'s contracts. -/
theorem chunk_step_of_leaf {Sc : Nat} (hleaf : LeafStep rt S) (hmal : MallocSpec rt Sc)
    (hS : fsz ≤ S) (hSc : Sc + fsz ≤ S) (hgrow : GrowOneSpecFor pnGrowOneSym 2 2 rt Sc) :
    ChunkStep rt S :=
  chunk_step_of_place (place_step_of hleaf hmal hS hSc) hS hSc hgrow

end

end

#guard_axioms place_step_of
#guard_axioms chunk_step_of_leaf

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
