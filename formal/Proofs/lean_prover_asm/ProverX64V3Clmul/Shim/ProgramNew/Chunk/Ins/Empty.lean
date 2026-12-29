module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.EmptyWalk
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Malloc
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Place
public import ProverAsm.Heavy

/-!
# A key's placement in the empty map (`PlaceEmpty`)

From `K` with the root `0` (the map empty): `malloc(368)` (`malloc_call`) returns to `M0`; a null
result calls `handle_alloc_error`, a stop entry (the allocation's failure, an environmental stop);
else the block is the region of `MB`, and the code writes the new root, a leaf holding the key and an
empty `Vec<u16>`, its length `1`, the map's height `0` and length `1`, and goes to the key's entry
`PG`.

- `PE`: the loop's facts with the map empty and the function holding the extra blocks `ex`;
  `PM0`, `PMB`: `M0`'s and `MB`'s, the block (ghost `81`) held.
- `mb_step` (`MB` to `PG`), `m0_step` (`M0` to `MB` or the stop), `place_empty`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] (rt : Runtime) (r : Run)

/-- **The loop's facts with the map empty**, the function holding the extra blocks `ex`, the
`w`th word a key. -/
def PE (cj w : Nat) (ex : List HeapBlock) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BlkG rt r cj ex g d ∧ cj < nBlk r.prog.length ∧
    g 67 = BitVec.ofNat 64 (16 * r.prog.length - 2 ^ 14 * (cj + 1)) ∧
    g 72 = g 31 + BitVec.ofNat 64 (8 * hiW r.prog.length cj) ∧
    loW cj < w ∧ w ≤ hiW r.prog.length cj ∧ g 74 = g 31 + BitVec.ofNat 64 (8 * w) ∧ g 71 = 0

/-- **`malloc` returned** (`M0`): a block `g 81`, unless `0`, held. -/
def PM0 (cj w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 81 ≠ 0 → PE rt r cj w [(g 81, 368)] g d

/-- **The new root's block** (`MB`): `g 81`, not `0`, held. -/
def PMB (cj w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 81 ≠ 0 ∧ PE rt r cj w [(g 81, 368)] g d

end

/-- The new root: a leaf holding the key `x`, its `Vec<u16>` empty (capacity `0`, buffer `2`). -/
def rootN (a : BitVec 64) (x : Nat) : FNode := ⟨a, 0, 0, 0, [(x, 0, 2, 0)], []⟩

theorem rootN_size (a : BitVec 64) (x : Nat) : (rootN a x).size = 368 := rfl

theorem flat_rootN (a : BitVec 64) (x : Nat) : flatBlocks [rootN a x] = [(a, 368)] := rfl

section
variable [Kraken.Labels] {rt : Runtime} {r : Run}

theorem pe_ghosts {cj w : Nat} {ex : List HeapBlock} {g g' : Nat → BitVec 64} {d : MachineData}
    (hg : ∀ j ∈ loopGhosts, g' j = g j) (h : PE rt r cj w ex g d) : PE rt r cj w ex g' d := by
  have e : ∀ j, j ∈ loopGhosts → g' j = g j := hg
  obtain ⟨hb, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨blkG_ghosts (fun j hj => e j (List.mem_append_left _ hj)) hb, h1, ?_, ?_, h4, h5, ?_, ?_⟩
  · rw [e 67 (by decide)]; exact h2
  · rw [e 72 (by decide), e 31 (by decide)]; exact h3
  · rw [e 74 (by decide), e 31 (by decide)]; exact h6
  · rw [e 71 (by decide)]; exact h7

end

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- `PE` across a leaf that writes the frame alone. -/
theorem pe_leaf (hr : r.Ok rt S) (hS : fsz ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S c P g st) (hc0 : c.rs[0]? = some (17, fsz + 8)) {Sy : SState} {d' : MachineData}
    (hm : Match (c.envAt r.k g st.data) Sy d') {lim : List (Nat × Nat × Nat)}
    (hlim : lim = [(0, 0, fsz)] ∨ lim = []) (hw : writesWithin Sy lim = true) {cj w : Nat}
    {ex : List HeapBlock} {g' : Nat → BitVec 64} (h : PE rt r cj w ex g' st.data) :
    PE rt r cj w ex g' d' := by
  obtain ⟨hs, hk, hdf⟩ := Chunk.leaf_mem hr hS hA hc0 hm hlim hw
  obtain ⟨hb, h1⟩ := h
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨Coll.blkG_congr hb (Coll.RtIn.agree hr.2 hrt hs fun _ h => h)
    (Coll.RtIn.stack hr.2 hrt hs hk hdf fun _ h => h), h1⟩

/-- The `MB` region's base plus `o`. -/
theorem mb_ptr {g : Nat → BitVec 64} {d : MachineData} (o : Nat) :
    (Sym.ptr 11 (o : Int)).eval (MB.envAt r.k g d) = g 81 + BitVec.ofNat 64 o := by
  show (MB.envAt r.k g d).base 11 + BitVec.ofInt 64 o = _
  rw [Env.base_eq (env := MB.envAt r.k g d) (b := g 81) (n := 368) rfl]
  congr 1

/-- **The new root** (`MB` to `PG`): the root a leaf holding the key, its `Vec` empty, the map's
height `0` and length `1`. -/
theorem mb_step (hr : r.Ok rt S) (hS : fsz ≤ S) {cj w : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S MB (PMB rt r cj w) g st) :
    Eventually (step1 Host.exe) (r.In S PG (PPG rt r cj w)) st := by
  obtain ⟨h81, hb, hcj, h67, h72, hlo, hhi, h74, h71⟩ := hA.p
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  have hrt0 := hrt
  obtain ⟨-, σ, -, -, -, -, ⟨hnd, -⟩, -, -⟩ := hrt0
  have hxnN : ((g 81, 368) : HeapBlock) ∈ (g 31, 128 * r.prog.length) ::
      bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ [(g 81, 368)] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨-, -, -, hnw, hlt, -, hown⟩ := nb_block hrt hxnN
  dsimp only at hnw hlt hown
  have hnw' : (g 81).toNat + 368 ≤ 2 ^ 64 := by unfold NoWrap at hnw; omega
  let env := MB.envAt r.k g st.data
  have hb11 : env.regions[11]? = some (g 81, 368) := rfl
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) weMB ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' hlf => ?_, trivial⟩
  obtain ⟨hm, _, hpc⟩ := hlf
  have hso : SameOutside st.data.dmem st'.data.dmem (InLim env limeBG) :=
    hm.sameOutside_within hA.wf ww_eB
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  -- the walk's bytes: the frame's, the new root's
  have hcls : ∀ a, InLim env limeBG a → InLim env [(0, 0, fsz)] a ∨ InRange (g 81) 368 a := by
    intro a ⟨q, hq, b, sz, hbq, h1, h2⟩
    simp only [limeBG, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl ⟨_, List.mem_singleton_self _, b, sz, hbq, h1, h2⟩
    · rw [hb11, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      refine .inr ((inRange_iff hnw').mpr ?_)
      simp only at h1 h2
      omega
  have hR : ∀ a, InLim env limeBG a → scratchRet r.m0 S a ∨ InRegions [((g 81, 368) : HeapBlock)] a := fun a h =>
    (hcls a h).imp (Coll.lim0_scratch hr.2 hS hA rfl) fun h => ⟨_, List.mem_singleton_self _, h⟩
  have hrt' := Coll.RtIn.write hr.2 hrt hso hk hm.df fun a h => (hR a h).imp id fun ⟨x, hx, hin⟩ =>
    ⟨x, by rw [List.mem_singleton] at hx; subst hx; exact hxnN, hin⟩
  have hagB : AgreeBlks ((g 31, 128 * r.prog.length) ::
      bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj) st.data.dmem
      st'.data.dmem := by
    intro b hb' t ht
    refine agree_other hr.2 hrt (W := [((g 81, 368) : HeapBlock)]) (fun x hx => by
        rw [List.mem_singleton] at hx; subst hx; exact hxnN) hso hR (b := b)
      (List.mem_append_left _ hb') (fun hbW => ?_) b (List.mem_singleton_self _) t ht
    rw [List.mem_singleton] at hbW
    exact (List.nodup_append.mp hnd).2.2 b hb' _ (List.mem_singleton_self _) hbW
  -- the new root's words
  have hu : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 368 →
      (∀ t < 8, findWrite 11 (o + t) weMB.S0.mem = some (v, t)) →
      UsizeAt st'.data.dmem (off (g 81) o) (v.eval env).toNat := fun ho hw =>
    ProverAsm.Bus.X64.usizeAt_of_bytes (ProverAsm.Bus.X64.word_at hm hb11 ho hw)
  have hpar : UsizeAt st'.data.dmem (g 81) 0 := by
    have : UsizeAt st'.data.dmem (off (g 81) 0) 0 := hu (by omega) weB_par
    simpa only [off, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using this
  have hkey : UsizeAt st'.data.dmem (off (g 81) 8) (g 78).toNat := hu (by omega) weB_key
  have hcap : UsizeAt st'.data.dmem (off (g 81) 96) 0 := hu (by omega) weB_cap
  have hptr : UsizeAt st'.data.dmem (off (g 81) 104) 2 := hu (by omega) weB_ptr
  have hvlen : UsizeAt st'.data.dmem (off (g 81) 112) 0 := hu (by omega) weB_vlen
  have hlen2 : ∀ t < 2, st'.data.dmem.get? (g 81 + BitVec.ofNat 64 362 + BitVec.ofNat 64 t) =
      some (byteOf ((Sym.lit 1).eval env) t) := by
    intro t ht
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem 11 _ _ hb11 (362 + t) (by omega)]
    unfold memByte
    rw [weB_len t ht]
  have hlen : WordAt st'.data.dmem (off (g 81) 362) 2 1 := by
    refine ⟨fun i hi => by simp only [off]; rw [hlen2 i hi]; rfl, ?_⟩
    show ((List.range 2).map fun i ↦
      ((st'.data.dmem.get? (g 81 + BitVec.ofNat 64 362 + BitVec.ofNat 64 i)).getD 0).toNat *
        256 ^ i).sum = 1
    rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlen2 0 (by omega),
      hlen2 1 (by omega), Option.getD_some]
    show (byteOf (BitVec.ofNat 64 1) 0).toNat * 256 ^ 0 +
      ((byteOf (BitVec.ofNat 64 1) 1).toNat * 256 ^ 1 + 0) = 1
    decide
  set n := rootN (g 81) (g 78).toNat with hn
  have hnAt : n.At st'.data.dmem := by
    refine ⟨by simp [hn, rootN], hlen, hpar, fun h => absurd rfl h, fun i hi => ?_, fun _ => rfl,
      fun h => absurd h (Nat.lt_irrefl 0)⟩
    obtain rfl : i = 0 := by simp only [hn, rootN, List.length_singleton] at hi; omega
    exact ⟨hkey, hcap, hptr, hvlen, Nat.le_refl _, (by decide : (0 : Nat) < 2 ^ 63)⟩
  have hlinks : Links [n] (g 81) 0 := {
    nodup := by simp
    hroot := ⟨n, List.mem_singleton_self _, rfl, rfl, rfl⟩
    ne0 := fun m hm => by rw [List.mem_singleton] at hm; subst hm; exact h81
    top := fun m hm _ => by rw [List.mem_singleton] at hm; subst hm; rfl
    up := fun m hm hp => by rw [List.mem_singleton] at hm; subst hm; exact absurd rfl hp
    down := fun m hm j hj => by
      rw [List.mem_singleton] at hm; subst hm; exact absurd hj (Nat.not_lt_zero _) }
  -- the ghosts at `PG`
  let g' := gOf σeBG env
  have e69 : g' 69 = g 81 := by
    have := mb_ptr (r := r) (g := g) (d := st.data) 0
    rw [BitVec.add_zero] at this
    exact this
  have e73 : g' 73 = g 81 := e69
  have e80 : g' 80 = g 81 := e69
  have e85 : g' 85 = g 81 + BitVec.ofNat 64 96 := mb_ptr (r := r) (g := g) (d := st.data) 96
  have e79 : g' 79 = 0 := rfl
  have e70 : g' 70 = 0 := rfl
  have e71 : g' 71 = 1 := by
    show BinOp.apply .add .W64 (g 71) (BitVec.ofNat 64 1) = 1
    rw [Chunk.add64, h71]; rfl
  have hgk : ∀ j ∈ blkGhosts ++ [67, 72, 74], g' j = g j := by
    intro j hj
    simp only [blkGhosts, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hbk : BlkG rt r cj (flatBlocks [n]) g' st'.data :=
    blkG_ghosts (fun j hj => hgk j (List.mem_append_left _ hj)) (blkG_of hb hagB hrt')
  have hvo : ∀ L, VecsOk [n] L := by
    intro L m hm v hv
    rw [List.mem_singleton] at hm
    subst hm
    simp only [hn, rootN, List.mem_singleton] at hv
    subst hv
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hP : PPG rt r cj w g' st'.data := by
    refine ⟨[n], n, ((g 78).toNat, 0, 2, 0), ⟨hbk, hcj, ?_, ?_, hlo.le, hhi, ?_, ?_, ?_, hvo _⟩,
      hlo, hvo _, List.mem_singleton_self _, e80.symm, by rw [e79]; rfl, ?_⟩
    · rw [hgk 67 (by decide)]; exact h67
    · rw [hgk 72 (by decide), hgk 31 (by decide)]; exact h72
    · rw [hgk 74 (by decide), hgk 31 (by decide)]; exact h74
    · rw [e69, e70, e71]
      exact .inr ⟨hlinks, fun m hm => by rw [List.mem_singleton] at hm; subst hm; exact hnAt, rfl⟩
    · rw [e71]; show 1 ≤ w - loW cj; omega
    · rw [e85, e80, e79]; rfl
  refine .done _ ⟨g', hA.next (B := PG) hm hpc (σ := σeBG) (p := 11) (lim := limeBG) ok_eBG ?_
    (fun q hq => ?_) (fun q hq => by cases hq) (fun a h => ?_) hP⟩
  · refine Coll.fresh_blk hr.2 hS hA (by decide +kernel) (B := PG) rfl (by decide)
      (fun j hj => by interval_cases j <;> rfl) hrt hxnN (o := 96) (n := 24) (by simp) (by decide)
      ?_ hk
    show some (g' 85, 24) = _
    rw [e85]
  · change q ∈ [(entS, 11, (-96 : Int))] at hq
    rw [List.mem_singleton] at hq
    subst hq
    show BinOp.apply .add .W64 (g' 80) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g' 79)
      (BinOp.apply .mul .W64 (g' 79) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) =
      (PG.envAt r.k g' st'.data).base 11 + BitVec.ofInt 64 (-96)
    rw [Env.base_eq (env := PG.envAt r.k g' st'.data) (b := g' 85) (n := 24) rfl, e85, e80, e79,
      Chunk.add64, Chunk.add64, Chunk.mul64, Chunk.mul64, BitVec.add_assoc,
      show BitVec.ofNat 64 96 + BitVec.ofInt 64 (-96) = 0 by decide]
    simp
  · rcases h with h | h
    · rcases inLim_append.mp h with h | h
      · exact .inl (covered_all (ex := []) (fun _ _ => rfl) cov_eBG h)
      · rcases hcls a h with h | h
        · exact .inl (covered_all (ex := []) (fun _ _ => rfl) cov_eBG0 h)
        · obtain ⟨t, ht, rfl⟩ := Coll.off_of_inRange hnw h
          exact .inr (hown t ht)
    · exact .inr h

/-- **`malloc` returned** (`M0`): a null result calls `handle_alloc_error` (a stop); else the block
is `MB`'s region, and the new root follows (`mb_step`). -/
theorem m0_step (hr : r.Ok rt S) (hS : fsz ≤ S) {cj w : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S M0 (PM0 rt r cj w) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨ r.In S PG (PPG rt r cj w) st') st := by
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) weM0 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `malloc` failed: `handle_alloc_error(8, 368)`
    refine (stop_leafAlloc hA (b := g 17) (n := fsz + 8) rfl (by decide) hm rsp_eStop (d := stopAt)
      (fun st1 hpc1 h8 hmap => stop_callAlloc hr.1 weStop (d' := 2106) (fun lf hlf => ?_) hpc1 h8 hmap) hpc).mono
      fun _ h => .inl h
    simp only [List.mem_singleton] at hlf
    subst hlf
    exact ⟨_, by simp [allocFailureEntries], rfl⟩
  · -- the block
    have hc1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 81) (g 81)) (BitVec.ofNat 64 0) =
        false := hc.1
    rw [Chunk.and64, Chunk.eq64] at hc1
    have h81 : g 81 ≠ 0 := fun h => by rw [h] at hc1; exact absurd hc1 (by decide)
    have hP := hA.p h81
    have hrt := hP.1.2.2.2.2.2.2.2.2.2.2.2
    have hxnN : ((g 81, 368) : HeapBlock) ∈ (g 31, 128 * r.prog.length) ::
        bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ [(g 81, 368)] :=
      List.mem_append_right _ (List.mem_singleton_self _)
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    refine (mb_step hr hS (hA.next (B := MB) hm hpc (σ := []) (p := 11) (lim := []) ok_eM0B ?_
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) cov_eM0B
        (by rwa [List.append_nil] at h))) .inr)
      ⟨h81, pe_leaf hr hS hA rfl hm (.inr rfl) ww_eM0 hP⟩)).mono fun _ h => .inr h
    refine Coll.fresh_blk hr.2 hS hA (by decide +kernel) (B := MB) rfl (by decide)
      (fun j hj => by interval_cases j <;> rfl) hrt hxnN (o := 0) (n := 368) (by simp) (by decide)
      ?_ hk
    show some (g 81, 368) = some (g 81 + BitVec.ofNat 64 0, 368)
    rw [BitVec.add_zero]

/-- **The empty map's placement**: from `K` with the root `0`, `malloc(368)` and the new root, to
the key's entry, or `handle_alloc_error` on the allocation's failure. -/
theorem place_empty (hS : fsz ≤ S) {Sc : Nat} (hSc : Sc + fsz ≤ S) (hmal : MallocSpec rt Sc) :
    PlaceEmpty rt S := by
  intro r hr cj w g st hA
  obtain ⟨⟨ns, hP, hlo, hlen1, -⟩, h69⟩ := hA.p
  obtain ⟨hb, hcj, h67, h72, -, hhi, h74, hmap, -, -⟩ := hP
  -- the map is empty
  obtain ⟨rfl, h71⟩ : ns = [] ∧ g 71 = 0 := by
    rcases hmap with ⟨-, rfl, h⟩ | ⟨hl, -, -⟩
    · exact ⟨rfl, BitVec.eq_of_toNat_eq (by rw [h]; rfl)⟩
    · obtain ⟨m, hm, hma, -, -⟩ := hl.hroot
      exact absurd (hma.trans h69) (hl.ne0 m hm)
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) weK ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `malloc(368)`
    have hlenK : K.rs.length = 11 := rfl
    refine Eventually.bind (malloc_call (A := K) (B := M0) (σc := σeKM) (j := 81) (p := 11)
      (n := 368) (P' := PM0 rt r cj w) hr hS hSc hmal hA (ex := []) hb rfl rfl
      (fun q b m hq h => absurd (hlenK ▸ regions_lt (B := K.toCut) h) (by omega)) hm hpc
      (by decide) (by decide) rdi_eK rsp_eK ww_eK0 ok_eKM cov_eKM (by decide) rfl rfl
      fun d2 hb2 _ h81 => ?_)
      fun st2 hA2 => m0_step hr hS hA2
    let g' := gC σeKM [(.rax, 81)] [] (K.envAt r.k g st.data) d2
    have hbk : BlkG rt r cj [(g' 81, 368)] g d2 := by
      have e : newBlk (g' 81) 368 = [(g' 81, 368)] := by
        unfold newBlk
        split
        · exact absurd ‹_› h81
        · rfl
      rw [List.nil_append, e] at hb2
      exact hb2
    refine pe_ghosts (g := g) (fun j hj => ?_) ⟨hbk, hcj, h67, h72, hlo, hhi, h74, h71⟩
    simp only [loopGhosts, blkGhosts, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> rfl
  · -- a root node: not here
    have hc1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 69) (g 69)) (BitVec.ofNat 64 0) =
        false := hc.1
    rw [Chunk.and64, Chunk.eq64, h69] at hc1
    exact absurd hc1 (by decide)

end

end

#guard_axioms place_empty

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
