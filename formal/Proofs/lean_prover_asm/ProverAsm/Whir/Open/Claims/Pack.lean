module

public import ProverAsm.Whir.Open.Claims.Packed
public import ProverAsm.Whir.Open.Claims.NewKit
public import ProverAsm.Whir.Open.Claims.Walks
import all ProverAsm.Whir.Open.Claims.Walks
import ProverAsm.Bus.X64.LayoutOf.Fn.Entry
import ProverAsm.Heavy

/-!
# The two packed forms of a new pattern's table are written (x86-64)

`pairs_loop`: from directive 2817 to 2849, the 128 groups of `pairs8`. `planar_loop`: from 2873 to 2907, those of `planar8`. `AtPack`: the first groups are written.
-/

namespace ProverAsm.Whir.Open.Claims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] claimsAfter openClaims openPowers equalBlocks

@[expose] public section

/-- **The first `n` groups of a packed form are written**: from the table `t` of 1024 entries in the block `(tp, 24 cap)` to the block of 24576 bytes at `pp`, in the order `src`. The loop's offset starts at `o`. The
memory was `m1` at its start. -/
structure AtPack [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own x : List (BitVec 64 × Nat)) (Te : Model.Whir.StackOpen.Terms) (F : List E) (more : List (Nat × Nat)) (t : Array E) (tp pp b : BitVec 64) (cap : Nat)
    (src : Nat → Nat) (o : Nat) (m1 : MachineData) (n : Nat) (m : MachineData) : Prop where
  built : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F more m
  words : keepsWords [] more = true
  mem : (pp, 24576) ∈ x
  tabmem : (tp, 24 * cap) ∈ own
  ne : (tp, 24 * cap) ≠ (pp, 24576)
  room : 1024 ≤ cap
  align : pp.toNat % 64 = 0
  tab : ∀ j < 1024, EAt m.dmem (off tp (24 * j)) (t.getD j 0)
  same : Same m0 a.ps [] (own.filter (· ∉ [(pp, 24576)])) m1.dmem m.dmem
  done : ∀ g < n, ∀ w < 24, WordAt m.dmem (off pp (192 * g + 8 * w)) 8 (groupWord t g (src w)).lane.toNat
  rax : reg m .rax = pp
  rcx : reg m .rcx = BitVec.ofNat 64 (o + 192 * n)
  rdx : reg m .rdx = BitVec.ofNat 64 (128 - n)
  rbx : reg m .rbx = b
  rbp : reg m .rbp = tp
  r14 : reg m .r14 = BitVec.ofNat 64 128

/-- A word as the loops copy it, by halves. -/
def halves (s : Nat) : Sym := .bin .or .W64 (.un .trunc .W32 (.var (26 + s))) (.bin .shl .W64 (.bin .shr .W64 (.var (26 + s)) (.lit 32)) (.lit 32))
def pairSym (w : Nat) : Sym := if w < 16 then halves (pairSrc w) else .var (26 + pairSrc w)
def planarSym (w : Nat) : Sym := halves (planarSrc w)

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m m' m1 : MachineData} {k cap n o : Nat}
  {lines : Nat → BitVec 64 × Nat} {own x : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {tp pp b : BitVec 64} {t : Array E} {src : Nat → Nat}
  {Te : Model.Whir.StackOpen.Terms} {F : List E} {more : List (Nat × Nat)}

local notation "Pack'" => AtPack rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F more t tp pp b cap src o m1

omit [Host] in
theorem sub_one {n : Nat} (h0 : 0 < n) (h1 : n < 2 ^ 64) : BinOp.sub.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (n - 1) := by
  rw [subW]
  refine BitVec.eq_of_toNat_eq ?_
  rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [natW h1, natW (by decide)]; omega), natW h1, natW (by decide), natW (by omega)]

/-- **The places of a group**, for a template. -/
theorem AtPack.place (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : n < 128) (h : Pack' n m) :
    Seen S m0 16 m.dmem (off tp (192 * n), 192) ∧ Seen S m0 16 m.dmem (off pp (192 * n), 192) ∧ Apart (off tp (192 * n)) 192 (off pp (192 * n)) 192 ∧
      (∀ s < 24, WordAt m.dmem (off tp (192 * n) + BitVec.ofNat 64 (8 * s)) 8 (BitVec.ofNat 64 (groupWord t n s).lane.toNat).toNat) ∧ ∀ o, o % 32 = 0 → (off (off pp (192 * n)) o).toNat % 2 ^ 5 = 0 := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  have hc := kept_clr E.home (by omega) h.built.mid.kept
  have hp := h.built.mid.held _ (List.mem_append_left _ h.mem)
  have hr := h.room
  have ha := h.align
  refine ⟨clr_own E hc h.tabmem (by simp only; omega) (by decide), clr_own E hc hp (by simp only; omega) (by decide),
    own_apart (a := a) h.built.mid.kept h.tabmem hp h.ne (by simp only; omega) (by simp only; omega) (by decide) (by decide), fun s hs ↦ ?_, fun o ho ↦ ?_⟩
  · rw [natW (UInt64.toNat_lt _)]
    exact group_word (h.tab _ (by omega))
  · rw [off_off, off, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- **After one more group.** -/
theorem AtPack.next (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : n < 128) (h : Pack' n m) {A : Cut2} {g : Nat → BitVec 64} {lf : Leaf} (hK : LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own [(pp, 24576)] A g lf m m')
    (hb : (A.regions g)[2]? = some (off pp (192 * n), 192)) (hsp : lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int))) (hw : writesWithin lf.S [(2, 0, 192)] = true)
    (hnew : ∀ w < 24, WordAt m'.dmem (off (off pp (192 * n)) (8 * w)) 8 (groupWord t n (src w)).lane.toNat) (rax : reg m' .rax = pp) (rcx : reg m' .rcx = BitVec.ofNat 64 (o + 192 * (n + 1)))
    (rdx : reg m' .rdx = BitVec.ofNat 64 (128 - (n + 1))) (rbx : reg m' .rbx = b) (rbp : reg m' .rbp = tp) (r14 : reg m' .r14 = BitVec.ofNat 64 128) : Pack' (n + 1) m' := by
  have hp := h.built.mid.held _ (List.mem_append_left _ h.mem)
  have hlt := (own_live h.built.mid.kept hp).2.2.2.2.2
  simp only at hlt
  have hW : WritesIn A g [(pp, 24576)] [(2, 0, 192)] := fun p hp ↦ by
    obtain rfl := List.mem_singleton.mp hp
    refine .inr ⟨by decide, fun b' n' hb' ↦ ?_⟩
    rw [hb] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    refine ⟨Nat.le_refl _, _, List.mem_cons_self, fun q hq ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := range_ex hq
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)
  obtain ⟨-, k2, k3⟩ := hK (o := 8) (f' := openFrame) [(2, 0, 192)] hsp (Nat.add_comm _ _) hw hW
  have hs2 : Same m0 a.ps [] (own.filter (· ∉ [(pp, 24576)])) m.dmem m'.dmem := k2
  have htm : (tp, 24 * cap) ∈ own.filter (· ∉ [(pp, 24576)]) := List.mem_filter.mpr ⟨h.tabmem, decide_eq_true fun hx ↦ h.ne (List.mem_singleton.mp hx)⟩
  have hr := h.room
  refine ⟨h.built.leaf hK (fun b hb ↦ List.mem_singleton.mp hb ▸ h.mem) [(2, 0, 192)] hsp hw hW rfl h.words fun _ h ↦ h, h.words, h.mem, h.tabmem, h.ne, h.room, h.align, fun j hj ↦ ?_, h.same.trans hs2 fun _ h ↦ h,
    fun g' hg w hw' ↦ ?_, rax, rcx, rdx, rbx, rbp, r14⟩
  · refine eAt_keep (fun u hu ↦ ?_) (h.tab j hj)
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs2.held _ htm _ (inRange_lt' (by simp only; omega))
  · by_cases hx : g' < n
    · refine (h.done g' hx w hw').of_agree fun u hu ↦ k3 _ (h.built.mid.kept.own_stk E.home hp (by
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_lt' (by omega))) fun p hp _ b' n' hb' hin ↦ ?_
      obtain rfl := List.mem_singleton.mp hp
      rw [hb] at hb'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      obtain ⟨v, hv, hy⟩ := range_ex hin
      rw [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at hy
      have := off_inj hy (by omega) (by omega)
      omega
    · obtain rfl : g' = n := by omega
      have := hnew w hw'
      rwa [off_off] at this

/-- **One group** of `pairs8`, from directive 2817. -/
theorem pairs_step (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) {n : Nat} (hn : n < 128) (ho : AtPack rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F more t tp pp b cap pairSrc 0 m1 n st.data)
    (hpc : st.pc = Host.addrOf (k + 2817)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ ((z.pc = Host.addrOf (k + 2817) ∧ n + 1 < 128) ∨ (z.pc = Host.addrOf (k + 2849) ∧ n + 1 = 128)) ∧
      AtPack rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F more t tp pp b cap pairSrc 0 m1 (n + 1) z.data) st := by
  obtain ⟨s1, s2, hap, hw, al⟩ := ho.place E hn
  let W := fun s ↦ BitVec.ofNat 64 (groupWord t n s).lane.toNat
  let g := ghosts m0 openFrame [off tp (192 * n), off pp (192 * n), pp, BitVec.ofNat 64 (0 + 192 * n), BitVec.ofNat 64 (128 - n), b, tp, BitVec.ofNat 64 128, W 0, W 1, W 2, W 3, W 4, W 5, W 6, W 7, W 8, W 9, W 10, W 11, W 12, W 13, W 14, W 15, W 16, W 17, W 18, W 19, W 20, W 21, W 22, W 23]
  have hrs : tD.regions g = frameReg m0 openFrame 16 :: [(off tp (192 * n), 192), (off pp (192 * n), 192)] := rfl
  have hcmp : CmpOp.eq.apply .W64 (BinOp.sub.apply .W64 (BitVec.ofNat 64 (128 - n)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = decide (n + 1 = 128) := by
    rw [sub_one (by omega) (by omega), eqN (by omega) (by decide)]
    exact decide_eq_decide.mpr (by omega)
  have align : ∀ o, o % 32 = 0 → ((alignFactAt 2 o (2 ^ 5)).1.eval (tD.envAt k g st.data)).toNat < (alignFactAt 2 o (2 ^ 5)).2 := fun o ho ↦ ProverAsm.Bus.X64.LayoutOf.Fn.align_ok (b := off pp (192 * n)) rfl (by decide) (al o ho)
  have hal : ∀ p : BitVec 64, BinOp.add.apply .W64 p (BitVec.ofNat 64 (0 + 192 * n)) = off p (192 * n) + BitVec.ofInt 64 0 := fun p ↦ by
    rw [addW, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 0), ← BitVec.add_assoc]
    rfl
  have hst : ∀ z cs stp, (⟨cs, wD.S0, stp⟩ : Leaf).Holds (tD.envAt k g st.data) k z → LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own [(pp, 24576)] tD g ⟨cs, wD.S0, stp⟩ st.data z.data →
      AtPack rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F more t tp pp b cap pairSrc 0 m1 (n + 1) z.data := fun z cs stp hl hK ↦ by
    have hs : ((List.range 24).all fun w ↦ hasWord tD wD.S0 2 (8 * w) (pairSym w)) = true := by decide +kernel
    have ev : ∀ w < 24, (pairSym w).eval (tD.envAt k g st.data) = W (pairSrc w) := fun w hw ↦ by
      interval_cases w <;> first | rfl | exact copied32 _
    refine ho.next E hn hK rfl (by dsimp only; decide +kernel) (by dsimp only; decide +kernel) (fun w hw ↦ ?_) (go_reg hl .rax (.var 20) (by dsimp only; decide +kernel) rfl) (go_reg hl .rcx (.bin .add .W64 (.lit 192) (.var 21)) (by dsimp only; decide +kernel) ?_)
      (go_reg hl .rdx (.bin .sub .W64 (.var 22) (.lit 1)) (by dsimp only; decide +kernel) ?_) (go_reg hl .rbx (.var 23) (by dsimp only; decide +kernel) rfl) (go_reg hl .rbp (.var 24) (by dsimp only; decide +kernel) rfl) (go_reg hl .r14 (.var 25) (by dsimp only; decide +kernel) rfl)
    · have := go_word' hl (r := 2) (o := 8 * w) rfl (pairSym w) (List.all_eq_true.mp hs w (List.mem_range.mpr hw)) (ev w hw)
      rwa [natW (UInt64.toNat_lt _)] at this
    · show BinOp.add.apply .W64 (BitVec.ofNat 64 192) (BitVec.ofNat 64 (0 + 192 * n)) = _
      rw [addW, ← BitVec.ofNat_add]
      congr 1
      omega
    · show BinOp.sub.apply .W64 (BitVec.ofNat 64 (128 - n)) (BitVec.ofNat 64 1) = _
      rw [sub_one (by omega) (by omega)]
      rfl
  refine built_go E ho.built [(pp, 24576)] (fun b hb ↦ List.mem_singleton.mp hb ▸ ho.built.mid.held _ (List.mem_append_left _ ho.mem)) wD hrs ⟨s1, s2, trivial⟩ (List.pairwise_pair.mpr hap) hpc rfl
    ⟨ho.rax, ho.rcx, ho.rdx, ho.rbx, ho.rbp, ho.r14, trivial⟩ ⟨hw 0 (by decide), hw 1 (by decide), hw 2 (by decide), hw 3 (by decide), hw 4 (by decide), hw 5 (by decide), hw 6 (by decide), hw 7 (by decide), hw 8 (by decide), hw 9 (by decide), hw 10 (by decide), hw 11 (by decide), hw 12 (by decide), hw 13 (by decide), hw 14 (by decide), hw 15 (by decide), hw 16 (by decide), hw 17 (by decide), hw 18 (by decide), hw 19 (by decide), hw 20 (by decide), hw 21 (by decide), hw 22 (by decide), hw 23 (by decide), trivial⟩ trivial ⟨hal tp, hal pp, trivial⟩ trivial ⟨align 0 (by decide), align 32 (by decide), align 64 (by decide), align 96 (by decide), trivial⟩ ⟨trivial, trivial, trivial⟩ hr
    ⟨fun z hl hz hK ↦ .done _ ⟨hz, .inl ⟨hl.2.2, ?_⟩, hst z _ _ hl hK⟩, fun z hl hz hK ↦ .done _ ⟨hz, .inr ⟨hl.2.2, ?_⟩, hst z _ _ hl hK⟩, trivial⟩
  · have h1 : (!CmpOp.eq.apply .W64 (BinOp.sub.apply .W64 (BitVec.ofNat 64 (128 - n)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = true := hl.2.1.1
    rw [hcmp] at h1
    have := of_decide_eq_false ((Bool.not_eq_true' _).mp h1)
    omega
  · have h1 : (!CmpOp.eq.apply .W64 (BinOp.sub.apply .W64 (BitVec.ofNat 64 (128 - n)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = false := hl.2.1.1
    rw [hcmp] at h1
    exact of_decide_eq_true (by simpa using h1)

/-- **All groups**, from directive 2817 to 2849. -/
theorem pairs_loop (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (h : AtPack rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F more t tp pp b cap pairSrc 0 m1 0 st.data)
    (hpc : st.pc = Host.addrOf (k + 2817)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 2849) ∧ AtPack rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F more t tp pp b cap pairSrc 0 m1 128 z.data) st := by
  have loop : ∀ l n, 128 - n = l → n < 128 → ∀ y, Reaches s0 y → y.pc = Host.addrOf (k + 2817) → AtPack rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F more t tp pp b cap pairSrc 0 m1 n y.data →
      Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 2849) ∧ AtPack rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F more t tp pp b cap pairSrc 0 m1 128 z.data) y := fun l ↦ by
    induction l with
    | zero => exact fun n h1 h2 ↦ absurd h1 (by omega)
    | succ l ih =>
      intro n h1 h2 y hy hpy h
      refine (pairs_step E h2 h hpy hy).bind fun z ⟨hz, hx, h'⟩ ↦ ?_
      rcases hx with ⟨hpz, hlt⟩ | ⟨hpz, he⟩
      · exact ih (n + 1) (by omega) hlt z hz hpz h'
      · exact .done _ ⟨hz, hpz, he ▸ h'⟩
  exact loop _ 0 rfl (by decide) st hr hpc h

/-- **One group** of `planar8`, from directive 2873. -/
theorem planar_step (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) {n : Nat} (hn : n < 128) (ho : AtPack rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F more t tp pp b cap planarSrc 160 m1 n st.data) (h15 : reg st.data .r15 = a.stackVec)
    (hpc : st.pc = Host.addrOf (k + 2873)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ ((z.pc = Host.addrOf (k + 2873) ∧ n + 1 < 128) ∨ (z.pc = Host.addrOf (k + 2907) ∧ n + 1 = 128)) ∧
      AtPack rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F more t tp pp b cap planarSrc 160 m1 (n + 1) z.data ∧ reg z.data .r15 = a.stackVec) st := by
  obtain ⟨s1, s2, hap, hw, al⟩ := ho.place E hn
  let W := fun s ↦ BitVec.ofNat 64 (groupWord t n s).lane.toNat
  let g := ghosts m0 openFrame [off tp (192 * n), off pp (192 * n), pp, BitVec.ofNat 64 (160 + 192 * n), BitVec.ofNat 64 (128 - n), b, tp, BitVec.ofNat 64 128, W 0, W 1, W 2, W 3, W 4, W 5, W 6, W 7, W 8, W 9, W 10, W 11, W 12, W 13, W 14, W 15, W 16, W 17, W 18, W 19, W 20, W 21, W 22, W 23, a.stackVec]
  have hrs : tO.regions g = frameReg m0 openFrame 16 :: [(off tp (192 * n), 192), (off pp (192 * n), 192)] := rfl
  have hcmp : CmpOp.eq.apply .W64 (BinOp.sub.apply .W64 (BitVec.ofNat 64 (128 - n)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = decide (n + 1 = 128) := by
    rw [sub_one (by omega) (by omega), eqN (by omega) (by decide)]
    exact decide_eq_decide.mpr (by omega)
  have align : ∀ o, o % 32 = 0 → ((alignFactAt 2 o (2 ^ 5)).1.eval (tO.envAt k g st.data)).toNat < (alignFactAt 2 o (2 ^ 5)).2 := fun o ho ↦ ProverAsm.Bus.X64.LayoutOf.Fn.align_ok (b := off pp (192 * n)) rfl (by decide) (al o ho)
  have hal : ∀ p : BitVec 64, BinOp.add.apply .W64 p (BitVec.ofNat 64 (160 + 192 * n)) = off p (192 * n) + BitVec.ofInt 64 160 := fun p ↦ by
    rw [addW, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 160), ← BitVec.add_assoc]
    rfl
  have hst : ∀ z cs stp, (⟨cs, wO.S0, stp⟩ : Leaf).Holds (tO.envAt k g st.data) k z → LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own [(pp, 24576)] tO g ⟨cs, wO.S0, stp⟩ st.data z.data →
      AtPack rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F more t tp pp b cap planarSrc 160 m1 (n + 1) z.data ∧ reg z.data .r15 = a.stackVec := fun z cs stp hl hK ↦ by
    have hs : ((List.range 24).all fun w ↦ hasWord tO wO.S0 2 (8 * w) (planarSym w)) = true := by decide +kernel
    have ev : ∀ w < 24, (planarSym w).eval (tO.envAt k g st.data) = W (planarSrc w) := fun w hw ↦ by
      interval_cases w <;> exact copied32 _
    refine ⟨ho.next E hn hK rfl (by dsimp only; decide +kernel) (by dsimp only; decide +kernel) (fun w hw ↦ ?_) (go_reg hl .rax (.var 20) (by dsimp only; decide +kernel) rfl) (go_reg hl .rcx (.bin .add .W64 (.lit 192) (.var 21)) (by dsimp only; decide +kernel) ?_)
      (go_reg hl .rdx (.bin .sub .W64 (.var 22) (.lit 1)) (by dsimp only; decide +kernel) ?_) (go_reg hl .rbx (.var 23) (by dsimp only; decide +kernel) rfl) (go_reg hl .rbp (.var 24) (by dsimp only; decide +kernel) rfl) (go_reg hl .r14 (.var 25) (by dsimp only; decide +kernel) rfl), go_reg hl .r15 (.var 50) (by dsimp only; decide +kernel) rfl⟩
    · have := go_word' hl (r := 2) (o := 8 * w) rfl (planarSym w) (List.all_eq_true.mp hs w (List.mem_range.mpr hw)) (ev w hw)
      rwa [natW (UInt64.toNat_lt _)] at this
    · show BinOp.add.apply .W64 (BitVec.ofNat 64 192) (BitVec.ofNat 64 (160 + 192 * n)) = _
      rw [addW, ← BitVec.ofNat_add]
      congr 1
      omega
    · show BinOp.sub.apply .W64 (BitVec.ofNat 64 (128 - n)) (BitVec.ofNat 64 1) = _
      rw [sub_one (by omega) (by omega)]
      rfl
  refine built_go E ho.built [(pp, 24576)] (fun b hb ↦ List.mem_singleton.mp hb ▸ ho.built.mid.held _ (List.mem_append_left _ ho.mem)) wO hrs ⟨s1, s2, trivial⟩ (List.pairwise_pair.mpr hap) hpc rfl
    ⟨ho.rax, ho.rcx, ho.rdx, ho.rbx, ho.rbp, ho.r14, h15, trivial⟩ ⟨hw 0 (by decide), hw 1 (by decide), hw 2 (by decide), hw 3 (by decide), hw 4 (by decide), hw 5 (by decide), hw 6 (by decide), hw 7 (by decide), hw 8 (by decide), hw 9 (by decide), hw 10 (by decide), hw 11 (by decide), hw 12 (by decide), hw 13 (by decide), hw 14 (by decide), hw 15 (by decide), hw 16 (by decide), hw 17 (by decide), hw 18 (by decide), hw 19 (by decide), hw 20 (by decide), hw 21 (by decide), hw 22 (by decide), hw 23 (by decide), trivial⟩ trivial ⟨hal tp, hal pp, trivial⟩ trivial ⟨align 0 (by decide), align 32 (by decide), align 64 (by decide), align 96 (by decide), align 128 (by decide), align 160 (by decide), trivial⟩ ⟨trivial, trivial, trivial⟩ hr
    ⟨fun z hl hz hK ↦ .done _ ⟨hz, .inl ⟨hl.2.2, ?_⟩, hst z _ _ hl hK⟩, fun z hl hz hK ↦ .done _ ⟨hz, .inr ⟨hl.2.2, ?_⟩, hst z _ _ hl hK⟩, trivial⟩
  · have h1 : (!CmpOp.eq.apply .W64 (BinOp.sub.apply .W64 (BitVec.ofNat 64 (128 - n)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = true := hl.2.1.1
    rw [hcmp] at h1
    have := of_decide_eq_false ((Bool.not_eq_true' _).mp h1)
    omega
  · have h1 : (!CmpOp.eq.apply .W64 (BinOp.sub.apply .W64 (BitVec.ofNat 64 (128 - n)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = false := hl.2.1.1
    rw [hcmp] at h1
    exact of_decide_eq_true (by simpa using h1)

/-- **All groups**, from directive 2873 to 2907. -/
theorem planar_loop (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (h : AtPack rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F more t tp pp b cap planarSrc 160 m1 0 st.data) (h15 : reg st.data .r15 = a.stackVec)
    (hpc : st.pc = Host.addrOf (k + 2873)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 2907) ∧ AtPack rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F more t tp pp b cap planarSrc 160 m1 128 z.data ∧ reg z.data .r15 = a.stackVec) st := by
  have loop : ∀ l n, 128 - n = l → n < 128 → ∀ y, Reaches s0 y → y.pc = Host.addrOf (k + 2873) → AtPack rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F more t tp pp b cap planarSrc 160 m1 n y.data → reg y.data .r15 = a.stackVec →
      Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 2907) ∧ AtPack rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F more t tp pp b cap planarSrc 160 m1 128 z.data ∧ reg z.data .r15 = a.stackVec) y := fun l ↦ by
    induction l with
    | zero => exact fun n h1 h2 ↦ absurd h1 (by omega)
    | succ l ih =>
      intro n h1 h2 y hy hpy h h15
      refine (planar_step E h2 h h15 hpy hy).bind fun z ⟨hz, hx, h'⟩ ↦ ?_
      rcases hx with ⟨hpz, hlt⟩ | ⟨hpz, he⟩
      · exact ih (n + 1) (by omega) hlt z hz hpz h'.1 h'.2
      · exact .done _ ⟨hz, hpz, he ▸ h'⟩
  exact loop _ 0 rfl (by decide) st hr hpc h h15

end

#guard_axioms pairs_loop
#guard_axioms planar_loop

end ProverAsm.Whir.Open.Claims
