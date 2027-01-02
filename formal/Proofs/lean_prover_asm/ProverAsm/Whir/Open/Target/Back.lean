module

public import ProverAsm.Whir.Open.Target.Others
public import ProverAsm.Contract.Whir.OpenTerms
public import ProverAsm.Whir.Open.Target.Walks
public import ProverAsm.Whir.Open.Target.More
import all ProverAsm.Whir.Open.Target.Walks
import all ProverAsm.Whir.Open.Target.More
import ProverAsm.Whir.Open.Calls.Args
import ProverAsm.Model.Whir.StackOpen.OpenEq
import ProverAsm.Whir.X64.FoldRows.Body
import ProverAsm.Whir.X64.FoldRows.Prologue
import ProverAsm.Runtime.Fragment
import ProverAsm.Bus.X64.Kit
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# The ring claim's block in its last size (x86-64)

From directive 2126 to 2271. The target goes to the frame, the first level's fold is read, and the code moves the one claim onto itself. Then it gives the block's last 24 bytes back with `realloc`. A refused `realloc` is a named end.
-/

namespace ProverAsm.Whir.Open.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Field.Lanes (lw0 lw1 lw2)
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover

open ProverAsm.Whir.X64.FoldRows (add64)

set_option Elab.async false

@[expose] public section

/-- The words at 2271, besides the offsets that `powW` has: the ring claims' `Vec` in the new block at `p`, its end in the old one at `p0`, and the first fold. -/
def backW (a : OpenArgs) (pw p0 p : BitVec 64) : List (Nat × Nat) := (40, p.toNat) :: (208, p0.toNat + 4632) :: (184, 4632) :: (192, 6) :: (136, 1) :: (104, p0.toNat) :: powW a pw

/-- The offsets of `backW`. -/
def backO : List Nat := 40 :: 208 :: 184 :: 192 :: 136 :: 104 :: powO

end

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 : MachineData} {d1 : DataMem} {k : Nat}
  {own : List (BitVec 64 × Nat)} {s : Sponge} {ws : List (Nat × Nat)} {s0 st st' : MachineState}
  {R : MachineState → Prop} {sb pt : BitVec 64 × Nat} {pw p q : BitVec 64} {cb ct : Nat} {sw : List E} {fs : List (Nat × Nat)} {f : Nat} {ws : List (Nat × Nat)}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Bag'" => Bag rt S σ T pool wp tb cell sc a m0 d1 (kbOf a pt ct pw)
local notation "Env'" => RingEnv rt S Sr σ T pool wp tb cell sc a m0 k

omit [Host] in
theorem off_off (a : BitVec 64) (i j : Nat) : off (off a i) j = off a (i + j) := by rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]

omit [Host] in
theorem config_mem (a : OpenArgs) : (a.config, 64) ∈ a.regions.tail := by
  rw [OpenArgs.regions, List.append_assoc]
  exact .tail _ (.tail _ (.head _))

omit [Host] in
theorem folds_mem (a : OpenArgs) : (a.configBufs.folds, 8 * a.levels.length) ∈ a.regions.tail := by
  rw [OpenArgs.regions, List.append_assoc]
  exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))

omit [Host] in
theorem config_sub (a : OpenArgs) : [(a.config, 64), (a.configBufs.folds, 8 * a.levels.length)].Sublist a.regions :=
  ((List.singleton_sublist.mpr (.tail _ (.tail _ (.tail _ (.head _))))).append (List.singleton_sublist.mpr (.tail _ (.head _)))).trans (List.sublist_append_left _ _)

omit [Host] in
/-- A word, as a byte of a region has it. -/
theorem word_byte {d : DataMem} {x : BitVec 64} {o v t i : Nat} (h : UsizeAt d (off x o) v) (ht : t < 8) (e : o + t = i) : (d.get? (x + BitVec.ofNat 64 i)).isSome := by
  have := (ProverAsm.Bus.X64.wordAt_of_usizeAt h).1 t ht
  rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, e] at this

/-- **The configuration at the entry**: its folds' buffer, the number of its levels, and the first level's fold, which is 6. -/
theorem config_entry (E : Env') : 0 < a.levels.length ∧ UsizeAt m0.dmem (off a.config 32) a.configBufs.folds.toNat ∧ UsizeAt m0.dmem (off a.config 40) a.levels.length ∧ UsizeAt m0.dmem a.configBufs.folds 6 ∧
    Mapped m0.dmem a.config 64 ∧ Mapped m0.dmem a.configBufs.folds (8 * a.levels.length) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hlad, -, -, -, -, -, -, -, -, ⟨⟨⟨c0, r0, r1, r2, -⟩, -⟩, ⟨⟨c1, f0, f1, f2, -⟩, -, hf⟩, q0, q1, -⟩, -⟩ := E.pre
  obtain ⟨q, rest, hlev⟩ := ProverAsm.Model.Whir.StackOpen.ladder_head _ _ _ hlad
  have hn : 0 < a.levels.length := by rw [hlev]; exact Nat.zero_lt_succ _
  rw [List.length_map] at f2
  rw [off_off] at f1 f2
  have f0w : UsizeAt m0.dmem a.configBufs.folds 6 := by
    have h := hf 0 (by rw [List.length_map]; exact hn)
    have e : ∀ (ls : List Whir.Level) (h : 0 < (ls.map (·.fold)).length), ls = ⟨Whir.initialFold, a.ρ, q⟩ :: rest → (ls.map (·.fold))[0] = 6 := by
      rintro _ _ rfl
      rfl
    rw [e _ _ hlev, Nat.mul_zero, off_zero] at h
    exact h
  have r0' : UsizeAt m0.dmem (off a.config 0) c0 := by rw [off_zero]; exact r0
  refine ⟨hn, f1, f2, f0w, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rcases (show i < 8 ∨ 8 ≤ i ∧ i < 16 ∨ 16 ≤ i ∧ i < 24 ∨ 24 ≤ i ∧ i < 32 ∨ 32 ≤ i ∧ i < 40 ∨ 40 ≤ i ∧ i < 48 ∨ 48 ≤ i ∧ i < 56 ∨ 56 ≤ i by omega) with h | h | h | h | h | h | h | h
    · exact word_byte r0' h (Nat.zero_add _)
    · exact word_byte r1 (t := i - 8) (by omega) (by omega)
    · exact word_byte r2 (t := i - 16) (by omega) (by omega)
    · exact word_byte f0 (t := i - 24) (by omega) (by omega)
    · exact word_byte f1 (t := i - 32) (by omega) (by omega)
    · exact word_byte f2 (t := i - 40) (by omega) (by omega)
    · exact word_byte q0 (t := i - 48) (by omega) (by omega)
    · exact word_byte q1 (t := i - 56) (by omega) (by omega)
  · exact word_byte (hf (i / 8) (by rw [List.length_map]; omega)) (Nat.mod_lt i (by decide)) (by omega)

/-- **A word of an argument at a cut** is the entry's. -/
theorem arg_word (E : Env') (b : Bag' fs f σ' own s ws st.data) {x : BitVec 64} {n o v : Nat} (hr : (x, n) ∈ a.regions.tail) (hm : Mapped m0.dmem x n) (ho : o + 8 ≤ n) (h : UsizeAt m0.dmem (off x o) v) :
    WordAt st.data.dmem (x + BitVec.ofNat 64 o) 8 v :=
  (ProverAsm.Bus.X64.wordAt_of_usizeAt h).of_agree fun i hi ↦ by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact arg_keep E.pre b.hold.kept hr (hm _ (by omega)) (inRange_lt' (by omega))

/-- The folds' buffer is apart from the configuration. -/
theorem config_apart (E : Env') : Apart a.config 64 a.configBufs.folds (8 * a.levels.length) := by
  have hE := E.pre
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hreg, -⟩, -⟩ := hE
  have h : [(a.config, 64), (a.configBufs.folds, 8 * a.levels.length)].Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := (List.pairwise_append.mp (List.pairwise_append.mp hreg.2).1).1.sublist (config_sub a)
  exact (List.pairwise_cons.mp h).1 _ (.head _)

/-- The configuration and its first fold at a cut, for a template. -/
theorem config_words (E : Env') (b : Bag' fs f σ' own s ws st.data) :
    a.levels.length ≠ 0 ∧ WordAt st.data.dmem (a.config + BitVec.ofNat 64 32) 8 a.configBufs.folds.toNat ∧ WordAt st.data.dmem (a.config + BitVec.ofNat 64 40) 8 a.levels.length ∧
      WordAt st.data.dmem (a.configBufs.folds + BitVec.ofNat 64 0) 8 6 ∧
      Seen S m0 16 st.data.dmem (a.config, 64) ∧ Seen S m0 16 st.data.dmem (a.configBufs.folds, 8) ∧ Apart a.config 64 a.configBufs.folds 8 ∧
      ∀ l ∈ runtimeSyms, Apart (gotAddr l) 8 a.config 64 ∧ Apart (gotAddr l) 8 a.configBufs.folds 8 := by
  obtain ⟨hn, f1, f2, f0, m1, m2⟩ := config_entry E
  have hk := b.hold.kept
  have s1 := arg_seen E.pre E.img hk (config_mem a) (show 0 < 64 by decide) m1
  have s2 := arg_seen E.pre E.img hk (folds_mem a) (Nat.mul_pos (show 0 < 8 by decide) hn) m2
  have s2' : Seen S m0 16 st.data.dmem (a.configBufs.folds, 8) := by
    have := s2.part (o := 0) (k := 8) (by show 0 + 8 ≤ 8 * a.levels.length; omega) (by decide)
    rwa [off_zero] at this
  have hap := config_apart E
  refine ⟨by omega, arg_word E b (config_mem a) m1 (by decide) f1, arg_word E b (config_mem a) m1 (by decide) f2, arg_word E b (folds_mem a) m2 (by omega) (by rw [off_zero]; exact f0), s1, s2', ?_,
    fun l hl ↦ ⟨arg_got E.pre hk (config_mem a) (show 0 < 64 by decide) hl, ?_⟩⟩
  · unfold Apart at hap ⊢
    omega
  · have := arg_got E.pre hk (folds_mem a) (Nat.mul_pos (show 0 < 8 by decide) hn) hl
    unfold Apart at this ⊢
    simp only at this
    omega

omit [Host] in
theorem and31_toNat (x : BitVec 64) : (BinOp.apply .and .W64 x (BitVec.ofNat 64 31)).toNat = x.toNat % 32 := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 5

/-- A held block is apart from the read-only data. -/
theorem own_table (E : Env') (b : Bag' fs f σ' own s ws st.data) {e r : BitVec 64 × Nat} (he : e ∈ own) (h0 : 0 < e.2) (hm : r ∈ openReadOnly) (hr : 0 < r.2) : Apart e.1 e.2 r.1 r.2 := by
  have Rr := ro_of E.pre E.img
  have hk := b.hold.kept
  refine Fragment.apart_of_disjoint h0 hr (own_live hk he).2.1 (Rr.off r hm).1.1 fun q hq hq' ↦ ?_
  have h2 := Rr.free q ⟨r, hm, hq'⟩
  rcases hk.own_src he hq with (hy | hy | ⟨i, hi, hy⟩) | ⟨r', hr', hy⟩
  · exact h2.1 hy
  · exact not_none_of_some (mapped_in (Rr.map r hm) hq') hy
  · exact h2.2.1 (inRegions_append.mpr (.inl (line_region hi hy)))
  · exact h2.2.1 ⟨r', List.mem_append_right _ (List.mem_cons_of_mem _ hr'), hy⟩

/-- A call of `realloc` by its name is one of the stage's. -/
theorem realloc_site {i : Nat} {calls : List LibSite} (h : (i, some "realloc@GOTPCREL") ∈ callsIn code 0 code.length) : LibSite.c "realloc" (Host.addrOf (k + (i + 1))) RefusedExit ∈ (openStage k calls).libs :=
  List.mem_append_left _ (List.mem_filterMap.mpr ⟨(i, "realloc@GOTPCREL"), List.mem_map.mpr ⟨_, h, rfl⟩, rfl⟩)

/-- **From 2126 to 2271**: the claim is in the block of 4632 bytes that `realloc` gives, or `realloc` refused it. -/
theorem to_rings (E : Env') (hN : NewBlock a pt ct pw p own) (hl : sw.length = 192) (b : Bag' [] openFrame σ' own s (doneW a pw p) st.data) (hc : ClaimAt a pt ct sw st.data.dmem p)
    (h12 : reg st.data .r12 = 1#64) (h13 : reg st.data .r13 = 4656#64) (hm : TwoLanes st.data .mm0) (hpc : st.pc = Host.addrOf (k + 2126)) (hr : Reaches s0 st) {calls : List LibSite}
    (stop : ∀ st', StageStop (openStage k calls) s0 st' → R st')
    (cont : ∀ st' σ'' own' p', st'.pc = Host.addrOf (k + 2271) → Bag' [] openFrame σ'' own' s (backW a pw p p') st'.data → (p', 4632) ∈ own' → (p', 4632) ∉ kbOf a pt ct pw →
      ClaimAt a pt ct sw st'.data.dmem p' → reg st'.data .r13 = 1#64 → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨env, x, y, hv⟩ := hm
  have hpl : p.toNat + 4656 ≤ 2 ^ 64 := (own_live b.hold.kept hN.held).2.1
  have hbl : NoWrap p 4632 := by show p.toNat + 4632 ≤ 2 ^ 64; omega
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8⟩ := config_words E b
  have hln : (BitVec.ofNat 64 a.levels.length).toNat = a.levels.length := ofNat_wd z3
  have T20 : GotTmpl 16 S m0 t20 "memmove" [a.config, reg st.data .r14, reg st.data .rax, p, BitVec.ofNat 64 a.levels.length, a.configBufs.folds, x.eval env, y.eval env] [(a.config, 64), (a.configBufs.folds, 8)] st.data.dmem :=
    ⟨by decide, rfl, fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact z5
      · exact z6, List.pairwise_pair.mpr z7, fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (z8 _ (by decide)).1
      · exact (z8 _ (by decide)).2⟩
  refine b.walk E (Nat.le_refl 16) T20 w20 hpc rfl rfl ⟨rfl, rfl, h12, h13, trivial⟩
    ⟨fw_ok T20 b (v := a.config.toNat) rfl (congrArg BitVec.toNat (BitVec.add_zero _)), fw_ok T20 b (v := p.toNat) rfl rfl, ⟨rfl, by rw [show (Sym.ptr 3 0).eval (t20.envAt k _ st.data) = a.configBufs.folds from BitVec.add_zero _]; exact z2⟩,
      ⟨rfl, by rw [show (Sym.var 23).eval (t20.envAt k _ st.data) = BitVec.ofNat 64 a.levels.length from rfl, hln]; exact z3⟩, ⟨rfl, z4⟩, trivial⟩
    ⟨got_base T20, trivial⟩ rfl ⟨vec_two hv rfl rfl, trivial⟩ ⟨al_slot E T20 288 (by decide) (by decide), trivial⟩ ⟨trivial, rfl, trivial⟩ hr ⟨fun s1 hl1 hr1 ↦ ?_, fun s1 hl1 hr1 ↦ ?_, trivial⟩
  · have h0 : BitVec.ofNat 64 a.levels.length = 0 := of_decide_eq_true (hl1.2.1.1 : CmpOp.apply .eq .W64 (BitVec.ofNat 64 a.levels.length) (BitVec.ofNat 64 0) = true)
    exact absurd (hln.symm.trans (congrArg BitVec.toNat h0)) z1
  obtain ⟨b1, -, o1⟩ := b.leaf (ws' := (136, 1) :: (104, p.toNat) :: powW a pw) (fs' := []) (f' := openFrame + 8) E (Nat.le_refl 16) T20 hl1 [(0, 0, 8), (0, 32, 40), (0, 200, 208), (0, 296, 320)] (o := 0) (wo := 136 :: 104 :: powO)
    (sub_cons (.head _) (sub_skip (sub_skip (sub_cons (.head _) (sub_skip (sub_skip fun _ h ↦ h)))))) (fun _ h ↦ h) rfl (by decide +kernel)
  have b1' := b1.word (leaf_ofr T20 hl1 192 (.lit 6) (n := 6) (by decide +kernel) rfl rfl)
  have c1 : ClaimAt a pt ct sw s1.data.dmem p := hc.copied hl hbl ((Eqs.ofOwn o1 (.inr ⟨_, hN.held, rfl, Nat.le_refl _⟩)).mono (show 4632 ≤ 4656 by decide))
  have hsrc := (blk_source E b1' (n := 4632) hN.held (x := 0) (o := 5248) (show 0 + 4632 ≤ 4656 by decide) (by decide) (by decide)).1
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hsrc
  refine b1'.moveB (n := 4632) E hN.held (show 4632 ≤ 4656 by decide) (by decide) taken_kb hN.out (D := p) hl1.2.2.1 (tmpl_reg hl1 (r := .rdi) (v := .var 22) (by decide +kernel))
    (by rw [tmpl_reg hl1 (r := .rdx) (v := .lit 4632) (by decide +kernel)]; rfl) (tmpl_reg hl1 (r := .rsi) (v := .var 22) (by decide +kernel)) hsrc (wo := 192 :: 136 :: 104 :: powO) rfl (by decide +kernel) hr1 fun s2 hpc2 b2 _ hsv2 hcp2 hr2 ↦ ?_
  rw [hl1.2.2.2] at hpc2
  have c2 := c1.copied hl hbl hcp2
  -- The block's last 24 bytes go back.
  have hro : (addrOf ".LCPI648_2", 32) ∈ openReadOnly := List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(".LCPI648_2", _), List.mem_append_left _ (List.mem_append_left _ (.tail _ (.tail _ (.head _)))), rfl⟩))
  have hal : (addrOf ".LCPI648_2").toNat % 32 = 0 := ((Ring.tables_at E.pre).2.1 (".LCPI648_2", _) (List.mem_append_left _ (List.mem_append_left _ (.tail _ (.tail _ (.head _)))))).1.2
  obtain ⟨g1, g2⟩ := table_seen E b2 hro (show 0 < 32 by decide)
  have gp := own_seen (n := 0) E.home (E.argsN (Nat.zero_le 16)) b2.hold.kept hN.held (k := 4656) (Nat.le_refl _) (by decide)
  have gg := GotTmpl.blk (A := t16) (l := "realloc") (N := 16) (vs := [p]) (e := (p, 4656)) (n := 4656) (Nat.le_refl 16) E b2 (by decide) hN.held (Nat.le_refl _) (by decide) rfl
  have T21 : GotTmpl 0 S m0 t21 "realloc" [p, addrOf ".LCPI648_2"] [(p, 4656), (addrOf ".LCPI648_2", 32)] s2.data.dmem :=
    ⟨by decide, rfl, fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact gp
      · exact g1, List.pairwise_pair.mpr (own_table E b2 hN.held (show 0 < 4656 by decide) hro (show 0 < 32 by decide)), fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact gg.got _ List.mem_cons_self
      · exact g2 _ (by decide)⟩
  refine b2.walk E (Nat.zero_le 16) T21 w21 hpc2 rfl rfl
    ⟨((hsv2 .rbp rfl).trans (tmpl_reg hl1 (r := .rbp) (v := .var 22) (by decide +kernel))).trans (BitVec.add_zero p).symm, ((hsv2 .rbx rfl).trans (tmpl_reg hl1 (r := .rbx) (v := .bin .add .W64 (.var 22) (.lit 4656)) (by decide +kernel))).trans (add64 _ _),
      (hsv2 .r14 rfl).trans (tmpl_reg hl1 (r := .r14) (v := .lit 1) (by decide +kernel)),
      ((hsv2 .r15 rfl).trans (tmpl_reg hl1 (r := .r15) (v := .bin .add .W64 (.lit 4656) (.var 22)) (by decide +kernel))).trans ((add64 _ _).trans (BitVec.add_comm _ _)),
      (hsv2 .r13 rfl).trans (tmpl_reg hl1 (r := .r13) (v := .lit 0) (by decide +kernel)), trivial⟩
    ⟨fw_ok T21 b2 (v := 1) rfl rfl, fw_ok T21 b2 (v := p.toNat) rfl (congrArg BitVec.toNat (BitVec.add_zero p)), trivial⟩ ⟨got_base T21, rfl, trivial⟩ rfl trivial ⟨?_, trivial⟩ ⟨rfl, trivial⟩ hr2 ⟨fun s3 hl3 hr3 ↦ ?_, trivial⟩
  · show (BinOp.apply .and .W64 (addrOf ".LCPI648_2" + BitVec.ofInt 64 0) (BitVec.ofNat 64 31)).toNat < 1
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, and31_toNat, hal]
    decide
  obtain ⟨b3, -, o3⟩ := b2.leaf (ws' := (192, 6) :: (136, 1) :: (104, p.toNat) :: powW a pw) (fs' := []) (f' := openFrame + 8) E (Nat.zero_le 16) T21 hl3 [(0, 0, 8), (0, 48, 56), (0, 192, 200), (0, 216, 224), (0, 648, 672), (0, 5256, 5288)] (o := 0)
    (wo := 192 :: 136 :: 104 :: powO) (fun _ h ↦ h) (fun _ h ↦ h) rfl (by decide +kernel)
  have b3' := (b3.word (leaf_ofr T21 hl3 184 (.lit 4632) (n := 4632) (by decide +kernel) rfl rfl)).word (leaf_ofr T21 hl3 208 (.ptr 2 4632) (n := p.toNat + 4632) (by decide +kernel) rfl (toNat_add_ofNat p 4632 (by omega)))
  have c3 : ClaimAt a pt ct sw s3.data.dmem p := c2.copied hl hbl ((Eqs.ofOwn o3 (.inr ⟨_, hN.held, rfl, Nat.le_refl _⟩)).mono (show 4632 ≤ 4656 by decide))
  refine b3'.realloc (n := 4632) E hN.held (show 4632 ≤ 4656 by decide) (by decide) taken_kb hN.out hl3.2.2.1 ((tmpl_reg hl3 (r := .rdi) (v := .ptr 2 0) (by decide +kernel)).trans (BitVec.add_zero p))
    (by rw [tmpl_reg hl3 (r := .rsi) (v := .lit 4632) (by decide +kernel)]; rfl) (wo := 208 :: 184 :: 192 :: 136 :: 104 :: powO) rfl (by decide +kernel) hr3 fun s4 σ4 own4 hpc4 hsp4 b4 hsv4 hcr hr4 hnew why ↦ ?_
  have T22 : GotTmpl 16 S m0 t22 "realloc" [reg s4.data .rax, a.stackVec] [] s4.data.dmem := .nil (by decide) rfl
  refine b4.walk E (Nat.le_refl 16) T22 w22 (hpc4.trans hl3.2.2.2) rfl rfl ⟨rfl, (hsv4 .rbx rfl).trans (tmpl_reg hl3 (r := .rbx) (v := .lit 4632) (by decide +kernel)), trivial⟩ ⟨fw_ok T22 b4 (v := a.stackVec.toNat) rfl rfl, trivial⟩ ⟨got_base T22, trivial⟩ rfl trivial trivial
    ⟨trivial, trivial, trivial⟩ (Reaches.refl s4) ⟨fun s5 hl5 hr5' ↦ ?_, fun s5 hl5 hr5' ↦ ?_, trivial⟩
  · have hz : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg s4.data .rax) (reg s4.data .rax)) (BitVec.ofNat 64 0) = true := hl5.2.1.1
    have h0 : reg s4.data .rax = 0 := of_decide_eq_true ((test_zero _).symm.trans hz)
    obtain ⟨b5, -, -⟩ := b4.leaf (ws' := []) (fs' := []) (f' := openFrame) E (Nat.le_refl 16) T22 hl5 [(0, 48, 56)] (o := 8) (wo := []) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ h) rfl (by decide +kernel)
    have T31 : GotTmpl 16 S m0 t31 "realloc" [] [] s5.data.dmem := .nil (by decide) rfl
    refine b5.walk E (Nat.le_refl 16) T31 w31 hl5.2.2 rfl rfl trivial trivial ⟨got_base T31, trivial⟩ rfl trivial trivial ⟨rfl, trivial⟩ hr5' ⟨fun s6 hl6 hr6 ↦ .done _ (stop s6 ?_), trivial⟩
    exact .lib (realloc_site (i := 2266) (by decide +kernel)) (.inr ⟨hl6.2.2.1, why h0⟩) ⟨s3, s4, ⟨hr3, hl3.2.2.1, hl3.2.2.2⟩, hcr, hpc4.trans hl3.2.2.2, hsp4, h0, trivial, hr6⟩
  have hz : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg s4.data .rax) (reg s4.data .rax)) (BitVec.ofNat 64 0) = false := hl5.2.1.1
  have h0 : reg s4.data .rax ≠ 0 := of_decide_eq_false ((test_zero _).symm.trans hz)
  obtain ⟨n1, n2, n3⟩ := hnew h0
  obtain ⟨b5, -, o5⟩ := b4.leaf (ws' := (208, p.toNat + 4632) :: (184, 4632) :: (192, 6) :: (136, 1) :: (104, p.toNat) :: powW a pw) (fs' := []) (f' := openFrame) E (Nat.le_refl 16) T22 hl5 [(0, 48, 56)] (o := 8) (wo := 208 :: 184 :: 192 :: 136 :: 104 :: powO)
    (fun _ h ↦ h) (fun _ h ↦ h) rfl (by decide +kernel)
  have hnw : NoWrap (reg s4.data .rax) 4632 := (own_live b4.hold.kept n1).2.1
  exact cont s5 σ4 own4 (reg s4.data .rax) hl5.2.2 (b5.word (leaf_ofr T22 hl5 40 (.var 19) (by decide +kernel) rfl rfl)) n1 n2
    ((c3.copied hl hnw n3).copied hl hnw (Eqs.ofOwn o5 (.inr ⟨_, n1, rfl, Nat.le_refl _⟩)))
    (((tmpl_reg hl5 (r := .r13) (v := .reg .r13) (by decide +kernel)).trans (hsv4 .r13 rfl)).trans (tmpl_reg hl3 (r := .r13) (v := .lit 1) (by decide +kernel))) (hr4.trans hr5')

end

#guard_axioms to_rings

end

end ProverAsm.Whir.Open.Target
