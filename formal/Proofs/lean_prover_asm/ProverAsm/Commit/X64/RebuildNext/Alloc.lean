module

public import ProverAsm.Commit.X64.RebuildNext.Run
public import ProverAsm.Bus.X64.Coarsen.Vec

/-!
# `Rebuild::new`'s iterator: the item's block

From `c42` the code writes the rest of the slice and the counter, then calls `malloc` for the run's `8 r` bytes
(`c42_step`). A null block stops at `handle_error`. Else a copy loop starts (`c60_step`): of sixteen elements when the
run has sixteen or more, of four when it has four or more, else of one.

A copy loop of `w` elements is at `PL` with `j` elements done: the block holds the group rows of the first `j` elements
of the run (`Blk`), and the loop ends at `w * (r / w)`. `to_loop` enters each of them.
-/

namespace ProverAsm.Commit.X64.RebuildNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables (NewBlk RtOk bytes_of_usizeAt)
open ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Commit.X64.RunLayers (add64 sub64 mul64 and64 eq64 ult64 ofNat_sub)
open ProverX64V3Clmul.Ntt.OpeningsRebuildNext

set_option Elab.async false

@[expose] public section

sym_walk w42 := run code (jumpTable code) cuts c42.i c42.S
sym_walk w60 := run code (jumpTable code) cuts c60.i c60.S

/-- The ghosts from `c60` on: the words written to the iterator and to the counter. -/
def fixD [Host] (a : NextArgs) (r : Nat) : List (Nat × BitVec 64) :=
  fixR a r ++ [(35, a.p + BitVec.ofNat 64 (8 * r)), (36, BitVec.ofNat 64 (a.subs.length - r)),
    (38, BitVec.ofNat 64 (a.n0 + r))]

/-! ## Values -/

/-- The end of a loop of sixteen. -/
theorem and16_eval {r : Nat} (hr : r < 2 ^ 64) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 18446744073709551600) =
      BitVec.ofNat 64 (16 * (r / 16)) := by
  rw [and64, show BitVec.ofNat 64 18446744073709551600 = BitVec.allOnes 64 <<< 4 by decide,
    ← BitVec.shiftLeft_ushiftRight]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  congr 1
  omega

/-- The end of a loop of four. -/
theorem and4_eval {r : Nat} (hr : r < 2 ^ 64) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 18446744073709551612) =
      BitVec.ofNat 64 (4 * (r / 4)) := by
  rw [and64, show BitVec.ofNat 64 18446744073709551612 = BitVec.allOnes 64 <<< 2 by decide,
    ← BitVec.shiftLeft_ushiftRight]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  congr 1
  omega

theorem low8_mod (r : Nat) : low .W8 (BitVec.ofNat 64 r) = low .W8 (BitVec.ofNat 64 (r % 256)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The code's test `r & 12 = 0` at 8 bits. -/
theorem test12 (r : Nat) : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 r) (BitVec.ofNat 64 12))
    (BitVec.ofNat 64 0) = decide (r % 16 < 4) := by
  have h : ∀ x < 256, CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 x) (BitVec.ofNat 64 12))
      (BitVec.ofNat 64 0) = decide (x % 16 < 4) := by decide +kernel
  have := h (r % 256) (Nat.mod_lt _ (by decide))
  rw [show r % 256 % 16 = r % 16 by omega] at this
  rw [← this]
  have hl : BinOp.apply .and .W8 (BitVec.ofNat 64 r) (BitVec.ofNat 64 12) =
      BinOp.apply .and .W8 (BitVec.ofNat 64 (r % 256)) (BitVec.ofNat 64 12) := by
    show ext .W8 (low .W8 _ &&& _) = ext .W8 (low .W8 _ &&& _)
    rw [low8_mod r]
  rw [hl]

/-- The mask, `rows - 1`. -/
theorem mask_eval {g : Nat} (hg : g < 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 (2 ^ g)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (2 ^ g - 1) := by
  rw [sub64, ofNat_sub Nat.one_le_two_pow (Nat.pow_lt_pow_right (by decide) hg)]

/-- A group row, `x & (rows - 1)`. -/
theorem row_eval {x g : Nat} (hx : x < 2 ^ 64) (hg : g < 64) :
    BitVec.ofNat 64 (2 ^ g - 1) &&& BitVec.ofNat 64 x = BitVec.ofNat 64 (x % 2 ^ g) := by
  have h := Nat.pow_lt_pow_right (a := 2) (by decide) hg
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (by omega : 2 ^ g - 1 < 2 ^ 64), Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx)]

/-! ## The loops' facts -/

/-- **The block, `j` of its `r` words written.** -/
def Blk [Host] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (a : NextArgs) (r : Nat) (q : BitVec 64)
    (j : Nat) (d : MachineData) : Prop :=
  d.df = false ∧ q ≠ 0 ∧ q.toNat % 8 = 0 ∧ ∃ σ, RtOk rt σ0 m0 σ d ∧ σ.live = (q, 8 * r) :: σ0.live ∧
    NewBlk σ0 m0 σ d q (8 * r) ∧ ∀ i < j, UsizeAt d.dmem (q + BitVec.ofNat 64 (8 * i)) (a.el i % 2 ^ a.g)

/-- **At a copy loop of `w` elements**, `j` of them done. -/
def PL [Host] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (a : NextArgs) (r w j : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  IsRun a.g a.subs r ∧ (∀ p ∈ fixD a r, g p.1 = p.2) ∧ j % w = 0 ∧ j + w ≤ w * (r / w) ∧
    g 37 = BitVec.ofNat 64 (2 ^ a.g - 1) ∧ g 39 = BitVec.ofNat 64 j ∧ g 42 = BitVec.ofNat 64 (w * (r / w)) ∧
    g 40 = a.p + BitVec.ofNat 64 (8 * j) ∧ g 41 = g 34 + BitVec.ofNat 64 (8 * j) ∧ Blk rt σ0 m0 a r (g 34) j d

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : NextArgs} {m0 : MachineData} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st st' : MachineState}

omit [Host] in
theorem fixD_parts [Host] {r : Nat} (h : ∀ p ∈ fixD a r, g p.1 = p.2) :
    (∀ p ∈ fixA a, g p.1 = p.2) ∧ g 29 = BitVec.ofNat 64 (a.el 0) ∧ g 32 = BitVec.ofNat 64 r ∧
      g 35 = a.p + BitVec.ofNat 64 (8 * r) ∧ g 36 = BitVec.ofNat 64 (a.subs.length - r) ∧
      g 38 = BitVec.ofNat 64 (a.n0 + r) := by
  have hi : ∀ (i : Nat) (p : Nat × BitVec 64), (fixD a r)[i]? = some p → g p.1 = p.2 := fun _ p hp =>
    h p (List.mem_of_getElem? hp)
  exact ⟨fun p hp => h p (List.mem_append_left _ (List.mem_append_left _ hp)), hi 10 _ rfl, hi 11 _ rfl, hi 12 _ rfl,
    hi 13 _ rfl, hi 14 _ rfl⟩

omit [Host] in
theorem fixD_of [Host] {r : Nat} (hx : ∀ p ∈ fixA a, g p.1 = p.2) (h1 : g 29 = BitVec.ofNat 64 (a.el 0))
    (h2 : g 32 = BitVec.ofNat 64 r) (h3 : g 35 = a.p + BitVec.ofNat 64 (8 * r))
    (h4 : g 36 = BitVec.ofNat 64 (a.subs.length - r)) (h5 : g 38 = BitVec.ofNat 64 (a.n0 + r)) :
    ∀ p ∈ fixD a r, g p.1 = p.2 := by
  intro p hp
  simp only [fixD, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | rfl | rfl | rfl
  · exact fixR_of hx h1 h2 p hp
  · exact h3
  · exact h4
  · exact h5

/-- The ghosts `fixD` keep their values across an edge. -/
theorem fixD_kept {σ : List (Nat × Sym)} {env : Env} {r : Nat} (hx : ∀ p ∈ fixD a r, env.vars p.1 = p.2)
    (h : GhostsKept σ [] [18, 20, 23, 24, 25, 21, 22, 26, 27, 28, 29, 32, 35, 36, 38] = true) :
    ∀ p ∈ fixD a r, gOf σ env p.1 = p.2 :=
  fun p hp => (ghostsKept_gOf (js := (fixD a r).map (·.1)) h (List.mem_map_of_mem hp)).trans (hx p hp)

omit [Host] in
theorem run_lt [Host] (hpre : NextPre rt S σ0 a m0) (hS : 80 ≤ S) {r : Nat} (hr : IsRun a.g a.subs r) :
    0 < r ∧ r ≤ a.subs.length ∧ a.n0 + r < 2 ^ 64 ∧ 8 * r < 2 ^ 64 := by
  have h1 := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hS0, hS1, -⟩ := hpre.1.1
  obtain ⟨⟨hnw, hap⟩, -⟩ := (mem_rw_ro hpre).2.1 (a.p, 8 * a.subs.length) (by simp [NextArgs.ro]) |>.2
  unfold NoWrap at hnw
  unfold Apart at hap
  dsimp only at hnw hap
  rw [ProverAsm.Bus.X64.LayoutTables.rsp_sub hS0] at hap
  have := hr.1
  have := hr.2.1
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **At a copy loop**, from its facts: the elements read and the words written are new regions. -/
theorem to_loop (hpre : NextPre rt S σ0 a m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) A P g st (rtRel σ0.own))
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {i n r w j : Nat} {rs : List (Reg64 × Sym)}
    {vs : List (RegMm × List Sym)} (hpc : st'.pc = Host.addrOf (k + i)) (hn : n = 8 * w) (hw0 : 0 < w)
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A (cL i n rs vs) 8 Sy lim = true)
    (hcov : ∀ x, InLim (A.envAt k g st.data) (A.dirty ++ lim) x →
      InLim ((cL i n rs vs).envAt k (gOf σ (A.envAt k g st.data)) st'.data) (cL i n rs vs).dirty x ∨
        Hp σ0 m0 (gOf σ (A.envAt k g st.data)) x)
    (hP : PL rt σ0 m0 a r w j (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) (cL i n rs vs) (PL rt σ0 m0 a r w j) (gOf σ (A.envAt k g st.data)) st'
      (rtRel σ0.own) := by
  obtain ⟨hr, hfx, -, hj, -, h39, -, h40, h41, -, -, -, σr, hrt, -, hnb, -⟩ := id hP
  have hx := (fixD_parts hfx).1
  have hle : j + w ≤ r := Nat.le_trans hj (Nat.mul_div_le r w)
  have hrl := hr.2.1
  subst hn
  let g' := gOf σ (A.envAt k g st.data)
  have hσ : σ.all (fun q => decide (18 ≤ q.1)) = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok; exact hok.1.1.1.1.1.1.1.1
  have hF : Fixed m0 80 g' := hA.fixed.of_low fun t ht => by
    show (sv σ t).eval _ = _
    rw [fixed_sv hσ ht]; rfl
  have hr8 : ((cL i (8 * w) rs vs).regions g')[8]? = some (g' 40, 8 * w) := rfl
  have hr9 : ((cL i (8 * w) rs vs).regions g')[9]? = some (g' 41, 8 * w) := rfl
  refine hA.next (B := cL i (8 * w) rs vs) hm hpc (σ := σ) (p := 8) (lim := lim) hok
    (fresh_tail hpre hS (base_of hpre hF) hx rfl rfl (hA.kept.trans (hm.kept_ro hA.wf)) fun t b n ht h => ?_)
    (fun q hq => ?_) (fun q hq => by cases hq) (fun x h => h.elim (hcov x) .inr) hP
  · have hlt : t < 10 := regions_lt (B := (cL i (8 * w) rs vs).toCut) h
    rcases show t = 8 ∨ t = 9 by omega with rfl | rfl
    · rw [hr8] at h
      cases h
      exact .inl ⟨by simp [cL], by simp [cL], j, w, ⟨hw0, by omega, h40⟩, rfl⟩
    · rw [hr9] at h
      cases h
      have hsub := hnb.sub (o := 8 * j) (n' := 8 * w) (by omega) (by omega)
      rw [← h41] at hsub
      exact .inr ⟨rfl, by simp [cL], by simp [cL], by omega, hsub.1, hsub.2.1, fun i hi => (hsub.2.2 i hi).1⟩
  · simp only [cL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show (elt 21 39).eval ((cL i (8 * w) rs vs).envAt k g' st'.data) = _ + BitVec.ofInt 64 0
      rw [Env.base_eq (show ((cL i (8 * w) rs vs).envAt k g' st'.data).regions[8]? = _ from hr8),
        elt_eval (env := (cL i (8 * w) rs vs).envAt k g' st'.data) (ghost hx).2.2.2.2.2.1 h39]
      exact h40.symm.trans (BitVec.add_zero _).symm
    · show (elt 34 39).eval ((cL i (8 * w) rs vs).envAt k g' st'.data) = _ + BitVec.ofInt 64 0
      rw [Env.base_eq (show ((cL i (8 * w) rs vs).envAt k g' st'.data).regions[9]? = _ from hr9),
        elt_eval (env := (cL i (8 * w) rs vs).envAt k g' st'.data) rfl h39]
      exact h41.symm.trans (BitVec.add_zero _).symm

/-! ## The call of `malloc` -/

/-- **The call of `malloc`**, from `c42`. -/
theorem c42_step (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 80 ≤ S)
    (hpre : NextPre rt S σ0 a m0) {r : Nat} (hr : IsRun a.g a.subs r)
    (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) c42 (Allocd rt σ0 m0 [] [] (fixR a r)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) c60
      (AllocdPost rt σ0 m0 [] [] (fixD a r) 34 (8 * r)) g st (rtRel σ0.own)) st := by
  have hS : 80 ≤ S := by omega
  have hfx := hA.p.2.2.1
  have hx : ∀ p ∈ fixA a, g p.1 = p.2 := fun p hp => hfx p (List.mem_append_left _ hp)
  have hg := ghost hx
  have h29 : g 29 = BitVec.ofNat 64 (a.el 0) := hfx (29, _) (List.mem_of_getElem? (l := fixR a r) (i := 10) rfl)
  have h32 : g 32 = BitVec.ofNat 64 r := hfx (32, _) (List.mem_of_getElem? (l := fixR a r) (i := 11) rfl)
  obtain ⟨h0, hle, hn0, h8⟩ := run_lt hpre hS hr
  have hmul : BinOp.apply .mul .W64 (g 32) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * r) := by
    rw [h32, mul64, ← BitVec.ofNat_mul, Nat.mul_comm]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w42 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  let σ : List (Nat × Sym) := [(35, .bin .add .W64 (.var 21) (.bin .mul .W64 (.var 32) (.lit 8))),
    (36, .bin .sub .W64 (.var 22) (.var 32)), (38, .bin .add .W64 (.var 32) (.var 26))]
  refine Eventually.mono (malloc_call_of_rt (hcr := hpre.2.1) (N := 8) (W := [1, 2, 4]) (B := c60) (n := 8 * r) (σs := σ) (j := 34)
    (p := 8) (lim := [(0, 0, 80), (2, 0, 16), (4, 0, 8)]) (fix' := fixD a r) (fun _ h => h) (fun _ h => .inl (.inl h))
    (fun _ h => .inl h) (ctx hpre hS) hSr hmal hA (std_cut hpre hS hA.fixed hx (by decide)) (by decide) rfl hm hpc rfl
    rfl ?_ (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
    (by decide +kernel) ?_ (by omega)) fun st2 h => ⟨_, h⟩
  · have : reg st1.data .rdi = _ := hm.regs .rdi (.bin .mul .W64 (.var 32) (.lit 8)) rfl
    rw [this]
    show (BinOp.apply .mul .W64 (g 32) (BitVec.ofNat 64 8)).toNat = _
    rw [hmul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8]
  · intro p hp d
    simp only [fixD, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | rfl | rfl | rfl
    · exact fix_gC (fix := fixR a r) (env := c42.envAt k g st.data) rfl hfx p hp d
    · show BinOp.apply .add .W64 (g 21) (BinOp.apply .mul .W64 (g 32) (BitVec.ofNat 64 8)) = _
      rw [hmul, add64, hg.2.2.2.2.2.1]
    · show BinOp.apply .sub .W64 (g 22) (g 32) = _
      rw [sub64, hg.2.2.2.2.2.2.1, h32, ofNat_sub hle (len_lt hpre)]
    · show BinOp.apply .add .W64 (g 32) (g 26) = _
      rw [h32, hg.2.2.2.2.2.2.2.1, add_ofNat, Nat.add_comm]

/-! ## After the call -/

/-- The cut of the copy loop of `w` elements. -/
def cW (w : Nat) : Cut2 := if w = 16 then c80 else if w = 4 then c102 else c118

/-- Some copy loop, past `j` elements. -/
def AtL (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (a : NextArgs) (m0 : MachineData) (r j : Nat)
    (st : MachineState) : Prop :=
  ∃ w j' g, (w = 16 ∨ w = 4 ∨ w = 1) ∧ j ≤ j' ∧
    At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) (cW w) (PL rt σ0 m0 a r w j') g st (rtRel σ0.own)

/-- **After `malloc`**: a stop, or the first copy loop. -/
theorem c60_step (hp : NativeRustcX64.Placed code k) (hpre : NextPre rt S σ0 a m0) (hS : 80 ≤ S) {r : Nat}
    (hr : IsRun a.g a.subs r)
    (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) c60 (AllocdPost rt σ0 m0 [] [] (fixD a r) 34 (8 * r)) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ProverX64V3Clmul.Runtime.AllocAbort st ∨ AtL k rt S σ0 a m0 r 0 st) st := by
  obtain ⟨hdf, -, hfx, σr, hrt, -, hcase⟩ := hA.p
  obtain ⟨hx, h29, h32, h35, h36, h38⟩ := fixD_parts hfx
  have hg := ghost hx
  obtain ⟨h0, hle, hn0, h8⟩ := run_lt hpre hS hr
  have hr64 : r < 2 ^ 64 := by omega
  have hT : ∀ t b n, 8 ≤ t → (c60.regions g)[t]? = some (b, n) → False := fun t b n ht h =>
    absurd (regions_lt (B := c60.toCut) h) (by show ¬t < 8; omega)
  have hult : ∀ x < 2 ^ 64, ∀ b : Bool, CmpOp.apply .ult .W64 (g 32) (BitVec.ofNat 64 x) = b → (b = true ↔ r < x) :=
    fun x hx b hb => by
      rw [h32, ult64, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr64, Nat.mod_eq_of_lt hx] at hb
      rw [← hb, decide_eq_true_eq]
  have h16 := hult 16 (by decide)
  have h4 := hult 4 (by decide)
  have hmask : BinOp.apply .sub .W64 (g 28) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (2 ^ a.g - 1) := by
    rw [hg.2.2.2.2.2.2.2.2.2, mask_eval (g_lt hpre)]
  -- the block, after a leaf that writes nothing
  have hblk : ∀ {Sy : SState} {st' : MachineState}, Match (c60.envAt k g st.data) Sy st'.data →
      writesWithin Sy [] = true → (SBool.cmp .eq .W64 (.bin .and .W64 (.var 34) (.var 34)) (.lit 0)).eval
        (c60.envAt k g st.data) = false → Blk rt σ0 m0 a r (g 34) 0 st'.data := fun hm hw hc => by
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 34) (g 34)) (BitVec.ofNat 64 0) = false at hc
    rw [eq64, and64, BitVec.and_self] at hc
    have hne : g 34 ≠ 0#64 := by simpa using hc
    obtain ⟨-, hl, hnb, hal⟩ := hcase.resolve_left fun h => hne h.1
    exact ⟨(df_leaf hm).trans hdf, hne, hal, σr, rtOk_leaf (ctx hpre hS) hA (std_cut hpre hS hA.fixed hx (by decide))
      hm hw (by decide +kernel) hrt (fun t ht b n h => (hT t b n ht h).elim), hl, hnb.kept (hm.kept_ro hA.wf),
      fun i hi => absurd hi (by omega)⟩
  have hcov : ∀ {B : Cut2} {σ : List (Nat × Sym)} {d : MachineData},
      (c60.dirty ++ []).all (covered σ [] c60 B) = true → ∀ x, InLim (c60.envAt k g st.data) (c60.dirty ++ []) x →
      InLim (B.envAt k (gOf σ (c60.envAt k g st.data)) d) B.dirty x ∨ Hp σ0 m0 (gOf σ (c60.envAt k g st.data)) x :=
    fun h x hx => .inl (covered_all (ex := []) (fun _ _ => rfl) h hx)
  have hz : ∀ b : BitVec 64, b = b + BitVec.ofNat 64 (8 * 0) := fun b => (BitVec.add_zero b).symm
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w60 ⟨rfl, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (.of_raw hpc.1 (by
      rw [show reg st'.data .rdi = 8#64 from hm.regs .rdi (.lit 8) rfl]
      decide) (hcase.resolve_right fun h => h.1 (by
        have h0 := hc.1
        change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 34) (g 34)) (BitVec.ofNat 64 0) = true at h0
        rw [eq64, and64, BitVec.and_self] at h0
        simpa using h0)).2.2))
  · have hr16 : 16 ≤ r := by
      have hc1 := hc.1
      simp only [SBool.eval, Bool.not_eq_true'] at hc1
      have := (h16 false hc1).not.mp (by decide)
      omega
    let σ : List (Nat × Sym) := [(37, .bin .sub .W64 (.var 28) (.lit 1)), (39, .lit 0),
      (42, .bin .and .W64 (.var 32) (.lit 18446744073709551600)), (40, .var 21), (41, .var 34)]
    exact .done _ (.inr ⟨16, 0, _, .inl rfl, Nat.le_refl _, to_loop (w := 16) hpre hS hA hm hpc rfl (by decide) (σ := σ)
      (lim := []) (by decide +kernel) (hcov (by decide +kernel)) ⟨hr, fixD_kept hfx (by decide), rfl, by omega,
        hmask, rfl, by
          show BinOp.apply .and .W64 (g 32) (BitVec.ofNat 64 18446744073709551600) = _
          rw [h32, and16_eval hr64], by
          show g 21 = _; rw [hg.2.2.2.2.2.1]; exact hz _, hz _, hblk hm (by decide +kernel) hc.2.2.1⟩⟩)
  · have hr4 : 4 ≤ r := by
      have hc1 := hc.2.1
      simp only [SBool.eval, Bool.not_eq_true'] at hc1
      have := (h4 false hc1).not.mp (by decide)
      omega
    let σ : List (Nat × Sym) := [(37, .bin .sub .W64 (.var 28) (.lit 1)), (39, .lit 0),
      (42, .bin .and .W64 (.var 32) (.lit 18446744073709551612)), (40, .var 21), (41, .var 34)]
    exact .done _ (.inr ⟨4, 0, _, .inr (.inl rfl), Nat.le_refl _, to_loop (w := 4) hpre hS hA hm hpc rfl (by decide)
      (σ := σ) (lim := []) (by decide +kernel) (hcov (by decide +kernel)) ⟨hr, fixD_kept hfx (by decide), rfl, by omega,
        hmask, rfl, by
          show BinOp.apply .and .W64 (g 32) (BitVec.ofNat 64 18446744073709551612) = _
          rw [h32, and4_eval hr64], by
          show g 21 = _; rw [hg.2.2.2.2.2.1]; exact hz _, hz _, hblk hm (by decide +kernel) hc.2.2.1⟩⟩)
  · let σ : List (Nat × Sym) := [(37, .bin .sub .W64 (.var 28) (.lit 1)), (39, .lit 0), (42, .var 32), (40, .var 21),
      (41, .var 34)]
    exact .done _ (.inr ⟨1, 0, _, .inr (.inr rfl), Nat.le_refl _, to_loop (w := 1) hpre hS hA hm hpc rfl (by decide)
      (σ := σ) (lim := []) (by decide +kernel) (hcov (by decide +kernel)) ⟨hr, fixD_kept hfx (by decide), rfl, by omega,
        hmask, rfl, by show g 32 = _; rw [h32, Nat.div_one, Nat.one_mul], by
          show g 21 = _; rw [hg.2.2.2.2.2.1]; exact hz _, hz _, hblk hm (by decide +kernel) hc.2.1⟩⟩)

end

end

end ProverAsm.Commit.X64.RebuildNext
