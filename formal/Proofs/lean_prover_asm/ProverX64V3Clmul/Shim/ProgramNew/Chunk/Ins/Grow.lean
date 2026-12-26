module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Push
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Swap
public import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.GrowOneSmall

/-!
# A key's insert: the `Vec` grown

`pg_step`: from the key's entry (`PG`) to the `Vec` with room (`PA`): when full, through
`RawVec<u16>::grow_one` (`GrowOneSmallFor`, for a capacity of at most `2^15`, as `VecsOk` bounds
it), which takes the entry's `RawVecInner` (the first 16 bytes of its `Vec`) and its buffer and
gives a buffer of twice the capacity, at least 4. `push_step`: `PG` to `H`, the push done.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (VecHdr BlocksLive NotOwned stackRegion Disjoint)
open ProverAsm.Statement.RawVec (GrowOnePreFor RawVecAt GrownPost)
open ProverAsm.Runtime.X64.GrowOne (GrowOneSmallFor)
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeOn)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

/-! ## A `Vec`'s header as numbers -/

theorem hdr_vec {cap ptr : Nat} (hc : cap < 2 ^ 64) :
    (⟨BitVec.ofNat 64 cap, BitVec.ofNat 64 ptr⟩ : VecHdr).block 2 = vecBlock 2 cap ptr := by
  have e : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  unfold VecHdr.block vecBlock
  split <;> split
  · rfl
  · rename_i h1 h2; exact absurd (by have := congrArg BitVec.toNat h1; simpa [e] using this) h2
  · rename_i h1 h2; exact absurd (BitVec.eq_of_toNat_eq (by simp [h2])) h1
  · simp only [e]

theorem hdr_vec' (h : VecHdr) : h.block 2 = vecBlock 2 h.cap.toNat h.ptr.toNat := by
  unfold VecHdr.block vecBlock
  split <;> split
  · rfl
  · rename_i h1 h2; exact absurd (by rw [h1]; rfl) h2
  · rename_i h1 h2; exact absurd (BitVec.eq_of_toNat_eq (by rw [h2]; rfl)) h1
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem beq_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h]
    refine beq_false_of_ne fun he => h ?_
    have := congrArg BitVec.toNat he
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem mem_vecBlock_eq {s c p : Nat} {b : HeapBlock} (h : b ∈ vecBlock s c p) :
    b = (BitVec.ofNat 64 p, s * c) ∧ c ≠ 0 := by
  unfold vecBlock at h
  split at h
  · cases h
  · rename_i hc
    exact ⟨List.mem_singleton.mp h, hc⟩

/-! ## The bytes a call may change -/

/-- A byte of a block apart from another is not in it. -/
theorem out_of_apart {x y : HeapBlock} (hx : NoWrap x.1 x.2) (hy : NoWrap y.1 y.2)
    (hap : Apart x.1 x.2 y.1 y.2) {i : Nat} (hi : i < x.2) :
    ¬InRegions [y] (x.1 + BitVec.ofNat 64 i) := by
  rintro ⟨z, hz, hin⟩
  rw [List.mem_singleton] at hz
  subst hz
  exact not_inRange_of_apart hx hy hap hi hin

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **From the key's entry to the `Vec` with room**: directly, or through `grow_one`, or to a stop
entry. -/
theorem pg_step (hr : r.Ok rt S) (hS : fsz ≤ S) {Sc : Nat} (hSc : Sc + fsz ≤ S)
    (hgrow : GrowOneSmallFor pnGrowOneSym 2 2 rt Sc) {cj w : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S PG (PPG rt r cj w) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨ r.In S PA (PPA rt r cj w) st') st := by
  obtain ⟨hp, hpre⟩ := hr
  obtain ⟨ns, n, v, hP, hlo, hvo, ⟨hn, hna, hv, h85⟩⟩ := hA.p
  have hP0 := hP
  obtain ⟨hb, hcj, h67, h72, hloW, hhiW, h74, hmap, hlen, hvo'⟩ := hP0
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨σ, hrtA⟩ := rtIn_iff.mp hrt
  have hrtA0 := hrtA
  obtain ⟨-, hrtσ, -, -, -, ⟨hnd, how⟩, hnf, -, -⟩ := hrtA0
  generalize hi : (g 79).toNat = i at hv h85
  have hil : i < n.vals.length := (List.getElem?_eq_some_iff.mp hv).1
  have hvi : n.vals[i] = v := (List.getElem?_eq_some_iff.mp hv).2
  obtain ⟨hl, hat, he⟩ : Links ns (g 69) (g 70).toNat ∧ (∀ m ∈ ns, m.At st.data.dmem) ∧
      entries ns = (g 71).toNat := by
    rcases hmap with ⟨-, rfl, -⟩ | h
    · cases hn
    · exact h
  have hnat := hat n hn
  have hi11 : i < 11 := by have := hnat.1; omega
  have hsz : 368 ≤ n.size := by unfold FNode.size; split <;> omega
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hnat.2.2.2.2.1 i hil
  rw [hvi] at a1 a2 a3 a4 a5 a6
  have hcap64 : v.2.1 < 2 ^ 64 := a2.1
  have hp64 : v.2.2.1 < 2 ^ 64 := a3.1
  have hl64 : v.2.2.2 < 2 ^ 64 := a4.1
  have hvc : v.2.2.2 ≤ w - 1 - loW cj ∧ v.2.1 ≤ 2 ^ 15 := hvo n hn v (List.mem_of_getElem? hv)
  have hw14 : w - loW cj ≤ 2 ^ 14 := by simp only [hiW, loW] at hhiW ⊢; omega
  set xn : HeapBlock := (n.a, n.size) with hxn
  have hxnF : xn ∈ flatBlocks ns := node_mem_flat hn
  have hxnL := (how xn (mem_nb_flat hxnF)).2.1
  obtain ⟨hxnM, hxnW, -, -, -, hxnlt⟩ := hrtσ.2.1.1.2.2 xn hxnL
  have hnlt : n.a.toNat + n.size < 2 ^ 64 := hxnlt
  have hnown : ∀ t < n.size, r.σ0.own (n.a + BitVec.ofNat 64 t) ∨ Unm r.m0 (n.a + BitVec.ofNat 64 t) :=
    (how xn (mem_nb_flat hxnF)).2.2
  -- the entry's `Vec` at `g 85`, its words
  have he85 : ∀ t, g 85 + BitVec.ofNat 64 t = n.a + BitVec.ofNat 64 (96 + 24 * i + t) := fun t => by
    rw [h85, ← hna, Repr.addr_add]
  let env := PG.envAt r.k g st.data
  have hb11 : env.regions[11]? = some (g 85, 24) := rfl
  have hld : ∀ o, o + 8 ≤ 24 → ∀ x, UsizeAt st.data.dmem (off n.a (96 + 24 * i + o)) x →
      env.load 11 o 8 = BitVec.ofNat 64 x := fun o _ x hx => by
    refine load_usize hb11 ?_
    rw [he85]
    exact hx
  have hcapL : env.load 11 0 8 = BitVec.ofNat 64 v.2.1 := hld 0 (by omega) _ (by simpa using a2)
  have hlenL : env.load 11 16 8 = BitVec.ofNat 64 v.2.2.2 :=
    hld 16 (by omega) _ (by rw [show 96 + 24 * i + 16 = 112 + 24 * i by omega]; exact a4)
  have hcond : (SBool.not (SBool.cmp .eq .W64 (.load 11 16 8) (.load 11 0 8))).eval env =
      !decide (v.2.2.2 = v.2.1) := by
    show (!CmpOp.apply .eq .W64 (env.load 11 16 8) (env.load 11 0 8)) = _
    rw [Chunk.eq64, hlenL, hcapL, beq_ofNat hl64 hcap64]
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wPG ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' hlf => ?_, fun st1 hlf => ?_, trivial⟩
  · -- room: to `PA`
    obtain ⟨hm, hc, hpc⟩ := hlf
    have hc1 : (SBool.not (SBool.cmp .eq .W64 (.load 11 16 8) (.load 11 0 8))).eval env = true := hc.1
    rw [hcond] at hc1
    have hne : v.2.2.2 ≠ v.2.1 := by simpa using hc1
    refine .done _ (.inr ⟨_, hA.next (B := PA) hm hpc (σ := σGA) (p := 12) (lim := []) ok_GA
      (fresh2_none (by decide)) (fun q hq => ?_) (fun q hq => by cases hq) (fun a h => ?_) ?_⟩)
    · change q ∈ [(entS, 11, (-96 : Int))] at hq
      rw [List.mem_singleton] at hq
      subst hq
      exact hA.m.aliases entS 11 (-96) rfl
    · rcases h with h | h
      · rw [List.append_nil] at h
        exact .inl (covered_all (ex := []) (fun _ _ => rfl) cov_GA h)
      · exact .inr h
    · have hdm : st'.data.dmem = st.data.dmem := Err.dmem_eq hm hA.wf ww_G0
      refine ⟨ns, n, v, ploop_ghosts (g := g) (fun j hj => Coll.gOf_none (by
          simp only [loopGhosts, blkGhosts, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl <;> rfl))
        (ploop_leaf ⟨hp, hpre⟩ hS hA rfl hm (.inr rfl) ww_G0 hP), hlo, hvo,
        ⟨hn, hna, by rw [show gOf σGA env 79 = g 79 from rfl, hi]; exact hv, by
          rw [show gOf σGA env 85 = g 85 from rfl, show gOf σGA env 80 = g 80 from rfl,
            show gOf σGA env 79 = g 79 from rfl, hi]; exact h85⟩, ?_, by omega⟩
      show (env.load 11 16 8).toNat = _
      rw [hlenL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]
  · -- full: `grow_one`
    obtain ⟨hm, hc, hpc⟩ := hlf
    have hc1 : (SBool.not (SBool.cmp .eq .W64 (.load 11 16 8) (.load 11 0 8))).eval env = false := hc.1
    rw [hcond] at hc1
    have heq : v.2.2.2 = v.2.1 := by simpa using hc1
    have hcap14 : v.2.1 ≤ 2 ^ 14 := by omega
    -- the call's leaf wrote its return address on the stack
    obtain ⟨hs1, hk01, hdf1⟩ := Chunk.leaf_mem ⟨hp, hpre⟩ hS hA rfl hm (.inl rfl) ww_G1
    have hk1 : Kept r.m0.dmem st1.data.dmem := hA.kept.trans hk01
    have hag1 := Coll.RtIn.agree hpre hrt hs1 fun _ h => h
    have hrsp := Err.rsp_call hA rfl hm rspG
    have hsc : ∀ a, scratch st1.data Sc a → scratchRet r.m0 S a := fun a h =>
      (Err.scratch_sub' hpre hSc hrsp h).1
    have hrdi : reg st1.data .rdi = g 85 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rdiG]
      show BitVec.ofNat 64 96 + entS.eval env = g 85
      have hal := hA.m.aliases entS 11 (-96) rfl
      rw [hal, Env.base_eq hb11, BitVec.add_comm, BitVec.add_assoc]
      rw [show BitVec.ofInt 64 (-96) + BitVec.ofNat 64 96 = 0 by decide]
      simp
    obtain ⟨σ, hrtA1⟩ := rtIn_iff.mp (Coll.RtIn.stack hpre hrt hs1 hk01 hdf1 fun _ h => h)
    have hrtA10 := hrtA1
    obtain ⟨-, hrtσ, -, -, -, ⟨hnd, how⟩, hnf, -, -⟩ := hrtA10
    have hxnL := (how xn (mem_nb_flat hxnF)).2.1
    obtain ⟨hxnM, hxnW, -, -, -, hxnlt⟩ := hrtσ.2.1.1.2.2 xn hxnL
    have hnat1 : n.At st1.data.dmem := hnat.congr fun b hb t ht => by
      rw [List.mem_singleton] at hb
      subst hb
      exact hag1 _ (mem_nb_flat hxnF) t ht
    obtain ⟨-, a2', a3', -, -, -⟩ := hnat1.2.2.2.2.1 i hil
    rw [hvi] at a2' a3'
    let h0 : VecHdr := ⟨BitVec.ofNat 64 v.2.1, BitVec.ofNat 64 v.2.2.1⟩
    have hblk0 : h0.block 2 = vecBlock 2 v.2.1 v.2.2.1 := hdr_vec hcap64
    have hcap15 : h0.cap.toNat ≤ 2 ^ 15 := by
      show (BitVec.ofNat 64 v.2.1).toNat ≤ 2 ^ 15
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap64]; omega
    obtain ⟨hS0, hS1⟩ := stack_facts hpre
    -- the blocks: the node `xn`, the entry's buffer `xv0` (none at capacity `0`)
    set xv0 := vecBlock 2 v.2.1 v.2.2.1 with hxv0
    have hxv0n : ∀ x ∈ xv0, x ∈ n.blocks := fun x hx => List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨v, List.mem_of_getElem? hv, hx⟩)
    have hxv0F : ∀ x ∈ xv0, x ∈ flatBlocks ns := fun x hx =>
      List.mem_flatMap.mpr ⟨n, hn, hxv0n x hx⟩
    obtain ⟨rest1, hperm1, hperm1', hrest1⟩ := flatBlocks_setN_perm
      (n' := n.setVal i (v.1, 0, 0, 0)) hl.nodup hn rfl
    have hnbnd : (n.blocks ++ rest1).Nodup := hperm1.nodup_iff.mp (nb_nodup_parts hnd).2
    have hxnx : ∀ x ∈ xv0, xn ≠ x := by
      intro x hx he
      have hno := (List.nodup_cons.mp (List.nodup_append.mp hnbnd).1).1
      have hmem : x ∈ FNode.vblocks n.vals := List.mem_flatMap.mpr ⟨v, List.mem_of_getElem? hv, hx⟩
      rw [← show (n.a, n.size) = x from he] at hmem
      exact hno hmem
    have hlive : ∀ x ∈ (g 31, 128 * r.prog.length) ::
        bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ flatBlocks ns,
        x ∈ σ.live := fun x hx => (how x hx).2.1
    have hLM := hrtσ.2.1.1.2.2
    have hxvB : ∀ x ∈ xv0, x ∈ σ.live ∧ Mapped st1.data.dmem x.1 x.2 ∧ NoWrap x.1 x.2 ∧
        x.1.toNat + x.2 < 2 ^ 64 ∧ Apart xn.1 xn.2 x.1 x.2 := fun x hx => by
      have hxl := hlive x (mem_nb_flat (hxv0F x hx))
      obtain ⟨hm1, hm2, -, -, -, hm6⟩ := hLM x hxl
      exact ⟨hxl, hm1, hm2, hm6,
        ProverAsm.Bus.X64.BTree.apart_of_mem hrtσ.2.1.1.2.1 hxnL hxl (hxnx x hx)⟩
    -- the entry's first 16 bytes and the stack
    have he85n : (g 85).toNat = n.a.toNat + (96 + 24 * i) := by
      rw [h85, ← hna, toNat_add_ofNat _ _ (by omega)]
    have hrsp1 : (rspOf st1.data).toNat = (rspOf r.m0).toNat - fsz := by
      rw [hrsp, toNat_sub_ofNat (by omega)]
    have hstk : (rspOf st1.data - BitVec.ofNat 64 Sc).toNat = (rspOf r.m0).toNat - fsz - Sc := by
      rw [toNat_sub_ofNat (by omega), hrsp1]
    -- a byte off the stack: a live block's
    have hoffstk : ∀ x ∈ σ.live, ∀ t < x.2,
        ¬InRange (rspOf st1.data - BitVec.ofNat 64 Sc) (Sc + 8) (x.1 + BitVec.ofNat 64 t) :=
      fun x hx t ht hin => live_off_stack hpre hnf hx ht (Err.scratch_sub hpre hSc hrsp hin).1
    have hentry : ∀ t < 24, g 85 + BitVec.ofNat 64 t = xn.1 + BitVec.ofNat 64 (96 + 24 * i + t) :=
      fun t _ => he85 t
    have hpreG : GrowOnePreFor 2 rt Sc σ h0 st1.data := by
      refine ⟨hrtA1.1, rtPre_call hpre hSc hrtA1.2.1 hk1 hrsp, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [hrdi]
        refine ⟨?_, ?_⟩
        · have := ProverAsm.Bus.X64.wordAt_of_usizeAt a2'
          rw [show (h0.cap).toNat = v.2.1 by
            show (BitVec.ofNat 64 v.2.1).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap64]]
          simpa only [off, h85, ← hna] using this
        · have := ProverAsm.Bus.X64.wordAt_of_usizeAt a3'
          rw [show (h0.ptr).toNat = v.2.2.1 by
            show (BitVec.ofNat 64 v.2.2.1).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp64],
            show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, he85,
            show 96 + 24 * i + 8 = 104 + 24 * i by omega]
          exact this
      · show 2 * (BitVec.ofNat 64 v.2.1).toNat < 2 ^ 63
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap64]; omega
      · rw [hblk0]
        exact fun x hx => ⟨(hxvB x hx).1, (hxvB x hx).2.1, (hxvB x hx).2.2.1⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · show (reg st1.data .rdi).toNat + 16 ≤ 2 ^ 64
          rw [hrdi, he85n]; omega
        · show (rspOf st1.data - BitVec.ofNat 64 Sc).toNat + (Sc + 8) ≤ 2 ^ 64
          rw [hstk]; omega
        · rw [hblk0] at hx; exact (hxvB x hx).2.2.1
      · rw [hblk0, hrdi]
        refine List.Pairwise.cons (fun y hy => ?_) (List.Pairwise.cons (fun y hy => ?_) ?_)
        · simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · refine Coll.apart_of_bytes (by unfold NoWrap; rw [he85n]; omega)
              (by unfold NoWrap; simp only [stackRegion]; rw [hstk]; omega) (by omega) (by simp only [stackRegion]; omega) fun t ht hin => ?_
            rw [hentry t (by omega)] at hin
            exact hoffstk xn hxnL _ (by show _ < n.size; omega) hin
          · have := Coll.apart_sub (o := 96 + 24 * i) (n := 16) (hxvB y hy).2.2.2.2
              (by show _ ≤ n.size; omega) hnlt
            rw [h85, ← hna]; exact this
        · exact ProverAsm.Bus.X64.BTree.apart_symm (Coll.apart_of_bytes (hxvB y hy).2.2.1
            (by unfold NoWrap; simp only [stackRegion]; rw [hstk]; omega)
            (hLM y (hxvB y hy).1).2.2.2.2.1 (by simp only [stackRegion]; omega)
            fun t ht hin => hoffstk y (hxvB y hy).1 t ht hin)
        · rcases (vecBlock_one 2 v.2.1 v.2.2.1 : AtMostOne xv0) with h | ⟨x, h⟩
          · rw [hxv0, h]; exact List.Pairwise.nil
          · rw [hxv0, h]; exact List.pairwise_singleton _ _
      · rintro p ⟨q, hq, hin⟩ ho
        rw [List.mem_singleton] at hq
        subst hq
        rw [hrdi] at hin
        obtain ⟨t, ht, rfl⟩ := Coll.off_of_inRange (by unfold NoWrap; rw [he85n]; omega) hin
        rw [hentry t (by omega)] at ho
        exact hrtσ.2.1.1.1 xn hxnL _ (by show _ < n.size; omega) ho
      · intro l hl t ht hin
        rw [hrdi] at hin
        refine hrtσ.2.1.2.1.2.1 xn hxnL l hl t ht ?_
        rw [inRange_iff (by unfold NoWrap at hxnW; exact hxnW)]
        rw [inRange_iff (by rw [he85n]; omega), he85n] at hin
        show n.a.toNat ≤ _ ∧ _ < n.a.toNat + n.size
        omega
    have hxnB := mem_nb_flat (s := (g 31, 128 * r.prog.length))
      (bc := bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj) hxnF
    have he16 : NoWrap (g 85) 16 := by unfold NoWrap; rw [he85n]; omega
    have hnode_old : ∀ t < n.size, ¬ProverAsm.Statement.TranscriptTier.InRegions (h0.block 2)
        (n.a + BitVec.ofNat 64 t) := by
      rintro t ht ⟨x, hx, hin⟩
      rw [hblk0] at hx
      exact not_inRange_of_apart hxnW (hxvB x hx).2.2.1 (hxvB x hx).2.2.2.2 ht hin
    have scratchOut : ∀ a, scratch st1.data Sc a →
        InRange (rspOf r.m0 - BitVec.ofNat 64 S) (S - fsz) a := by
      intro a h
      obtain ⟨h1, h2⟩ := Err.scratch_sub' hpre hSc hrsp h
      unfold scratchRet at h1
      rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0] at h1
      rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
      omega
    have unm : ∀ a, (st1.data.dmem.get? a).isNone → Unm r.m0 a := fun a h => by
      unfold Unm
      cases h0 : r.m0.dmem.get? a with
      | none => rfl
      | some _ =>
        have := hk1 a (by rw [h0]; rfl)
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
    -- the call's footprint misses the live blocks but the node and the old buffer, and the node's
    -- bytes but the `RawVecInner`
    let R : BitVec 64 → Prop := fun p ↦ σ.own p ∨ scratch st1.data Sc p ∨
      (InRange (g 85) 16 p ∨ ProverAsm.Statement.TranscriptTier.InRegions (h0.block 2) p) ∨
      (st1.data.dmem.get? p).isNone
    have hkeep : ∀ x ∈ σ.live, x ≠ xn → x ∉ xv0 → ∀ t < x.2, ¬R (x.1 + BitVec.ofNat 64 t) := by
      intro x hx hxn hxv t ht h
      obtain ⟨hxm, hxw, -, -, -, -⟩ := hLM x hx
      rcases h with h | h | (h | ⟨y, hy, hin⟩) | h
      · exact hrtσ.2.1.1.1 x hx t ht h
      · exact live_off_stack hpre hnf hx ht (Err.scratch_sub' hpre hSc hrsp h).1
      · obtain ⟨t', ht', he'⟩ := Coll.off_of_inRange he16 h
        rw [he85 t'] at he'
        exact not_inRange_of_apart hxw hxnW
          (ProverAsm.Bus.X64.BTree.apart_of_mem hrtσ.2.1.1.2.1 hx hxnL hxn) ht
          (by rw [he']; exact ProverAsm.Bus.X64.BTree.inRange_off (by show _ < n.size; omega) (by omega))
      · rw [hblk0] at hy
        exact not_inRange_of_apart hxw (hxvB y hy).2.2.1
          (ProverAsm.Bus.X64.BTree.apart_of_mem hrtσ.2.1.1.2.1 hx (hxvB y hy).1
            fun he => hxv (he ▸ hy)) ht hin
      · have := hxm t ht
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
    have hkeepN : ∀ t < n.size, ¬(96 + 24 * i ≤ t ∧ t < 112 + 24 * i) →
        ¬R (n.a + BitVec.ofNat 64 t) := by
      intro t ht htw h
      rcases h with h | h | (h | h) | h
      · exact hrtσ.2.1.1.1 xn hxnL t ht h
      · exact live_off_stack hpre hnf hxnL ht (Err.scratch_sub' hpre hSc hrsp h).1
      · obtain ⟨t', ht', he'⟩ := Coll.off_of_inRange he16 h
        rw [he85 t'] at he'
        have := congrArg BitVec.toNat he'
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
        omega
      · exact hnode_old t ht h
      · have := hxnM t ht
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
    have climB : ∀ a, InRange (g 85) 16 a → InLim env climG a := fun a h => by
      rw [inRange_iff he16] at h
      exact ⟨(11, 0, 16), List.mem_singleton_self _, g 85, 24, hb11, by simp only; omega,
        by simp only; omega⟩
    refine Eventually.mono (At2.callS hA hm hpc (hgrow σ h0 hcap15) hpreG rfl (σ := σGA) (res := [])
      (resM := []) (p := 12) (lim := [(0, 0, fsz)]) (clim := climG) (cp := [])
      (Rc := fun a ↦ σ.own a ∨ scratch st1.data Sc a ∨
        ProverAsm.Statement.TranscriptTier.InRegions (h0.block 2) a ∨ (st1.data.dmem.get? a).isNone)
      ok_GgA ?_) fun st2 h => h.elim (fun h => .inr ⟨_, h⟩) .inl
    intro st2 hq
    obtain ⟨σ', h', hpost, hraw', hcap', hsz', -, -, -, hlive', hmov, -, -, hhq, hdf2⟩ := hq
    rw [hrdi] at hpost hraw'
    have hso : SameOutside st1.data.dmem st2.data.dmem R := hpost.2.2.2.1
    let g' := gC σGA [] [] env st2.data
    have hceff : CallEff env (Out r.σ0 S r.m0) r.m0 PA g' 12 climG
        (fun a ↦ σ.own a ∨ scratch st1.data Sc a ∨
          ProverAsm.Statement.TranscriptTier.InRegions (h0.block 2) a ∨
          (st1.data.dmem.get? a).isNone) st1.data st2.data := {
      frame := hso.mono fun a h => by
        rcases h with h | h | (h | h) | h
        · exact .inr (.inl (.inl h))
        · exact .inr (.inl (.inr (.inl h)))
        · exact .inl (climB a h)
        · exact .inr (.inl (.inr (.inr (.inl h))))
        · exact .inr (.inl (.inr (.inr (.inr h))))
      rc := fun a h => by
        rcases h with h | h | ⟨x, hx, hin⟩ | h
        · rcases hrtA1.2.1.2.2 a h with h | h
          · exact .inl (.inl h)
          · exact .inr h
        · exact .inl (.inr (scratchOut a h))
        · rw [hblk0] at hx
          obtain ⟨t, ht, rfl⟩ := Coll.off_of_inRange (hxvB x hx).2.2.1 hin
          rcases (how x (mem_nb_flat (hxv0F x hx))).2.2 t ht with h | h
          · exact .inl (.inl h)
          · exact .inr h
        · exact .inr (unm a h)
      apart := fun r' b sz hr' t ht h => by
        have hr12 : r' < 12 := regions_lt (B := PG.toCut) hr'
        rcases Nat.lt_or_ge r' 11 with h11 | h11
        · obtain ⟨ho, hu, -, hsc'⟩ := Err.base_byte hpre hS hA rfl rfl h11 hr' ht
          rcases h with h | h | ⟨x, hx, hin⟩ | h
          · exact (hrtA1.2.1.2.2 _ h).elim ho hu
          · exact hsc' (Err.scratch_sub' hpre hSc hrsp h)
          · rw [hblk0] at hx
            obtain ⟨t', ht', he'⟩ := Coll.off_of_inRange (hxvB x hx).2.2.1 hin
            rcases (how x (mem_nb_flat (hxv0F x hx))).2.2 t' ht' with h | h
            · exact ho (he' ▸ h)
            · exact hu (he' ▸ h)
          · have hmp : (st1.data.dmem.get? (b + BitVec.ofNat 64 t)).isSome :=
              hk01 _ (hA.wf.mapped r' b sz hr' t ht)
            rw [Option.isNone_iff_eq_none.mp h] at hmp
            cases hmp
        · obtain rfl : r' = 11 := by omega
          rw [hb11, Option.some.injEq, Prod.mk.injEq] at hr'
          obtain ⟨rfl, rfl⟩ := hr'
          rw [he85 t] at h
          have ht' : 96 + 24 * i + t < n.size := by omega
          rcases h with h | h | h | h
          · exact hrtσ.2.1.1.1 xn hxnL _ ht' h
          · exact live_off_stack hpre hnf hxnL ht' (Err.scratch_sub' hpre hSc hrsp h).1
          · exact hnode_old _ ht' h
          · have := hxnM _ ht'
            rw [Option.isNone_iff_eq_none.mp h] at this
            cases this
      kept := hpost.1.2
      saved := hpost.1.1 }
    refine ⟨hceff, (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => ?_),
      (fun q hq => by cases hq), (fun a h => ?_), ?_⟩
    · change q ∈ [(entS, 11, (-96 : Int))] at hq
      rw [List.mem_singleton] at hq
      subst hq
      exact hA.m.aliases entS 11 (-96) rfl
    · rcases h with h | h
      · rcases inLim_append.mp h with h | h
        · exact .inl (covered_all (gC_gok σGA [] [] env st2.data) cov_GgA h)
        · obtain ⟨q, hq, b, sz, hbq, h1, h2⟩ := h
          simp only [climG, List.mem_singleton] at hq
          subst hq
          rw [hb11, Option.some.injEq, Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          obtain ⟨t, ht, rfl⟩ := addr_of_range (b := g 85) (n := 16) (a := a) (by simp only at h1; omega)
            (by simp only at h2; omega)
          rw [he85 t]
          exact .inr (.inl (hnown _ (by omega)))
      · exact .inr (.inl h)
    -- the `Vec` grown
    have hc' : h'.cap.toNat = max (2 * v.2.1) 4 := by
      rw [hcap']
      show max (2 * (BitVec.ofNat 64 v.2.1).toNat) 4 = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap64]
    have hnew0 : h'.block 2 = vecBlock 2 h'.cap.toNat h'.ptr.toNat := hdr_vec' h'
    have hdiff : ∀ b ∈ vecBlock 2 h'.cap.toNat h'.ptr.toNat, b ∉ xv0 := by
      intro b hb hb0
      obtain ⟨rfl, -⟩ := mem_vecBlock_eq hb
      obtain ⟨he', hc0⟩ := mem_vecBlock_eq hb0
      have := congrArg Prod.snd he'
      simp only at this
      omega
    set v' : Nat × Nat × Nat × Nat := (v.1, h'.cap.toNat, h'.ptr.toNat, v.2.2.2) with hv'
    set n' := n.setVal i v' with hn'
    obtain ⟨rest1, hp1, hp1', hrest1⟩ := flatBlocks_setN_perm (n' := n') hl.nodup hn rfl
    obtain ⟨rest2, hp2, hp2'⟩ := blocks_setVal_perm n i hil v'
    rw [hvi] at hp2
    have hnd1 : (n.blocks ++ rest1).Nodup := hp1.nodup_iff.mp (nb_nodup_parts hnd).2
    have hperm : ((g 31, 128 * r.prog.length) ::
        bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ flatBlocks ns).Perm
        (xv0 ++ ((g 31, 128 * r.prog.length) ::
          bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ (rest2 ++ rest1))) :=
      (List.Perm.append_left _ (hp1.trans ((hp2.append_right rest1).trans
        (by rw [List.append_assoc])))).trans (perm_swap3 _ _ _)
    have hperm' : ((g 31, 128 * r.prog.length) ::
        bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ flatBlocks (setN ns n')).Perm
        (vecBlock 2 h'.cap.toNat h'.ptr.toNat ++ ((g 31, 128 * r.prog.length) ::
          bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ (rest2 ++ rest1))) :=
      (List.Perm.append_left _ (hp1'.trans ((hp2'.append_right rest1).trans
        (by rw [List.append_assoc])))).trans (perm_swap3 _ _ _)
    rw [hnew0, hblk0] at hlive'
    have hrt2 := RtInAt.swap hpre hrtA1 hperm hperm' (vecBlock_one _ _ _) (vecBlock_one _ _ _)
      hdiff hpost hk1 hdf2 (fun a h => ?_) hsc hlive' (fun b hb t ht => ?_) hhq
    rotate_left
    · rcases h with h | ⟨x, hx, hin⟩
      · obtain ⟨t, ht, rfl⟩ := Coll.off_of_inRange he16 h
        rw [he85 t]
        exact ⟨xn, hxnB, ProverAsm.Bus.X64.BTree.inRange_off (by show _ < n.size; omega) (by omega)⟩
      · rw [hblk0] at hx
        exact ⟨x, mem_nb_flat (hxv0F x hx), hin⟩
    · rw [hnew0, hblk0] at hmov
      rcases hmov with he' | hH
      · exfalso
        have hc0 : h'.cap.toNat ≠ 0 := by omega
        have hm1 : (BitVec.ofNat 64 h'.ptr.toNat, 2 * h'.cap.toNat) ∈
            vecBlock 2 h'.cap.toNat h'.ptr.toNat := by simp [vecBlock, hc0]
        exact hdiff _ hm1 (he' ▸ hm1)
      · rcases ((hH b hb).2.2 t ht).1 with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inr (by rw [hblk0]; exact h)))
    -- memory agrees on the function's other blocks
    have hagree : ∀ x ∈ (g 31, 128 * r.prog.length) ::
        bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ flatBlocks ns,
        x ≠ xn → x ∉ xv0 → ∀ t < x.2, st2.data.dmem.get? (x.1 + BitVec.ofNat 64 t) =
          st.data.dmem.get? (x.1 + BitVec.ofNat 64 t) := fun x hx hxn hxv t ht =>
      (hso _ (hkeep x (hlive x hx) hxn hxv t ht)).trans (hag1 x hx t ht)
    have hagB : AgreeOn ((g 31, 128 * r.prog.length) ::
        bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj) st.data.dmem
        st2.data.dmem := fun x hx t ht =>
      hagree x (List.mem_append_left _ hx) (fun he => (nb_nodup_parts hnd).1 x hx xn hxnF he)
        (fun hv0 => (nb_nodup_parts hnd).1 x hx x (hxv0F x hv0) rfl) t ht
    have hbk' : BlkG rt r cj (flatBlocks (setN ns n')) g st2.data :=
      blkG_of hb hagB (rtIn_iff.mpr ⟨σ', hrt2⟩)
    -- the node
    have hagN' : ∀ t < n.size, ¬(96 + 24 * i ≤ t ∧ t < 112 + 24 * i) →
        st2.data.dmem.get? (n.a + BitVec.ofNat 64 t) = st.data.dmem.get? (n.a + BitVec.ofNat 64 t) :=
      fun t ht htw => (hso _ (hkeepN t ht htw)).trans (hag1 _ hxnB t ht)
    have hcapU : UsizeAt st2.data.dmem (off n.a (96 + 24 * i)) h'.cap.toNat := by
      have := ProverAsm.Bus.X64.usizeAt_of_wordAt hraw'.1 h'.cap.isLt
      simpa only [off, h85, ← hna] using this
    have hptrU : UsizeAt st2.data.dmem (off n.a (104 + 24 * i)) h'.ptr.toNat := by
      have := ProverAsm.Bus.X64.usizeAt_of_wordAt hraw'.2 h'.ptr.isLt
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, he85,
        show 96 + 24 * i + 8 = 104 + 24 * i by omega] at this
      exact this
    have hlenU : UsizeAt st2.data.dmem (off n.a (112 + 24 * i)) v.2.2.2 :=
      usize_win a4 fun t h1 h2 => hagN' t (by omega) (by omega)
    have hn'At : n'.At st2.data.dmem := by
      have := hnat.setEntry hil (fun t ht htw => hagN' t ht (by omega)) hcapU hptrU hlenU
        (show v.2.2.2 ≤ h'.cap.toNat by omega) (show h'.cap.toNat < 2 ^ 63 by omega)
      rwa [hvi] at this
    have hmap' : MapAt st2.data.dmem (g 69) (g 70).toNat (g 71).toNat (setN ns n') := by
      refine MapAt.setN (.inr ⟨hl, hat, he⟩) hn (sameLinks_setVal _ _ _) hn'At
        (fun m hm hma => ?_) (by simp [FNode.setVal])
      have hmR := hrest1 m hm hma (m.a, m.size) List.mem_cons_self
      intro x hx t ht
      rw [List.mem_singleton] at hx
      subst hx
      refine hagree _ (mem_nb_flat (node_mem_flat hm)) (fun he' => hma ?_) (fun hv0 => ?_) t ht
      · exact congrArg Prod.fst he'
      · exact (List.nodup_append.mp hnd1).2.2 _ (hxv0n _ hv0) _ hmR rfl
    have hvo2 : VecsOk (setN ns n') (w - 1 - loW cj) := by
      intro m hm x hx
      rcases mem_setN hm with rfl | ⟨hm, -⟩
      · simp only [hn', FNode.setVal] at hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        simp only [List.length_set] at hj
        rw [List.getElem_set]
        split
        · exact ⟨hvc.1, by simp only [hv']; omega⟩
        · exact hvo n hn _ (List.getElem_mem _)
      · exact hvo m hm x hx
    refine ⟨setN ns n', n', v', ploop_ghosts (g := g) (fun j hj => ?_)
      ⟨hbk', hcj, h67, h72, hloW, hhiW, h74, hmap', hlen, hvo2.mono (by omega)⟩, hlo, hvo2,
      ⟨setN_mem hn rfl, by rw [show gC σGA [] [] (PG.envAt r.k g st.data) st2.data 80 = g 80 from rfl]; exact hna,
        by rw [show gC σGA [] [] (PG.envAt r.k g st.data) st2.data 79 = g 79 from rfl, hi]; exact List.getElem?_set_self hil,
        by rw [show gC σGA [] [] (PG.envAt r.k g st.data) st2.data 85 = g 85 from rfl, show gC σGA [] [] (PG.envAt r.k g st.data) st2.data 80 = g 80 from rfl,
          show gC σGA [] [] (PG.envAt r.k g st.data) st2.data 79 = g 79 from rfl, hi]; exact h85⟩, ?_, by simp only [hv']; omega⟩
    · simp only [loopGhosts, blkGhosts, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;> rfl
    · show (env.load 11 16 8).toNat = _
      rw [hlenL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]

/-- **The push**: from the key's entry (`PG`) to the next word (`H`), the `Vec` grown if full, the
word's index pushed, or a stop entry (`grow_one`'s allocation failure). -/
theorem push_step (hr : r.Ok rt S) (hS : fsz ≤ S) {Sc : Nat} (hSc : Sc + fsz ≤ S)
    (hgrow : GrowOneSmallFor pnGrowOneSym 2 2 rt Sc) (cj w : Nat) :
    r.Reach S PG (PPG rt r cj w) fun st ↦ AtAllocFailure st ∨ r.In S H (PH rt r cj w) st := by
  intro g st hA
  refine Eventually.bind (pg_step hr hS hSc hgrow hA) fun st1 h => ?_
  rcases h with h | ⟨g1, hA1⟩
  · exact .done _ (.inl h)
  · exact (pb_step hr (pa_pb hr hS hA1)).mono fun _ h => .inr h

end

end

#guard_axioms push_step

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
