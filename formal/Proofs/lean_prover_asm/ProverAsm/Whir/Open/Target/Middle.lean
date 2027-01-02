module

public import ProverAsm.Whir.Open.Target.Front
public import ProverAsm.Whir.Open.Target.Walks
public import ProverAsm.Whir.Open.Target.More
import all ProverAsm.Whir.Open.Target.Walks
import all ProverAsm.Whir.Open.Target.More
import ProverAsm.Whir.X64.FoldRows.Body
import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Values
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# The one state moves into a new block: up to the transposition (x86-64)

From directive 1650 to 1760. A refused block of 4656 bytes is a named end. The state goes through two places of the frame to 10280. Of its slices the stretch keeps nothing: what the code computes of them goes into the
target alone, which has no name here.
-/

namespace ProverAsm.Whir.Open.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Field.Lanes (lw0 lw1 lw2)
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The words that the stretch sets before the block's allocation, and that stay. -/
def powW (a : OpenArgs) (pw : BitVec 64) : List (Nat × Nat) :=
  (168, a.rest.length) :: (344, a.rest.length + 1) :: (352, pw.toNat) :: (144, pw.toNat + 24) :: (96, pw.toNat) :: (64, 3) :: (440, 2) :: baseW a

/-- Those of the block and of the ring switch's `Vec`. -/
def blkW (a : OpenArgs) (sb : BitVec 64 × Nat) (cb : Nat) (pw : BitVec 64) : List (Nat × Nat) := (40, 4656) :: (48, cb) :: (88, sb.1.toNat + 1560) :: (80, sb.1.toNat) :: powW a pw

/-- The same from the first copy on, with the new block at `p`. -/
def newW (a : OpenArgs) (sb : BitVec 64 × Nat) (cb : Nat) (pw p : BitVec 64) : List (Nat × Nat) := (24, 0) :: (104, p.toNat) :: (152, 1) :: blkW a sb cb pw

/-- The offsets of `blkW` and `newW`. -/
def powO : List Nat := [168, 344, 352, 144, 96, 64, 440, 16, 72, 216, 256, 280, 336, 18064, 128, 272]
def blkO : List Nat := 40 :: 48 :: 88 :: 80 :: powO
def newO : List Nat := 24 :: 104 :: 152 :: blkO

/-- **The new block** at `p`, of 4656 bytes. -/
structure NewBlock (a : OpenArgs) (pt : BitVec 64 × Nat) (ct : Nat) (pw p : BitVec 64) (own : List (BitVec 64 × Nat)) : Prop where
  held : (p, 4656) ∈ own
  out : (p, 4656) ∉ kbOf a pt ct pw

/-- The first power of the batching challenge. -/
def firstPower (a : OpenArgs) : E := (openPowers a).headD 0

end

public section

/-- Limb `j` of scalar `i`, as a word. -/
theorem es_word {d : DataMem} {p : BitVec 64} {xs : List E} (h : EsAt d p xs) {i : Nat} (hi : i < xs.length) (j : Fin 3) :
    WordAt d (p + BitVec.ofNat 64 (24 * i + 8 * j.val)) 8 (xs[i].limb j).lane.toNat := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact ProverAsm.Bus.X64.wordAt_of_usizeAt (ProverAsm.Bus.X64.LayoutTables.esAt_limb (ProverAsm.Bus.X64.BalanceCallees.FoldHalves.esAt_get h hi) j)

/-- The first power's words. -/
theorem first_words {a : OpenArgs} {d : DataMem} {p : BitVec 64} (h : EsAt d p (openPowers a)) :
    WordAt d (p + BitVec.ofNat 64 0) 8 (lw0 (firstPower a)).toNat ∧ WordAt d (p + BitVec.ofNat 64 8) 8 (lw1 (firstPower a)).toNat ∧ WordAt d (p + BitVec.ofNat 64 16) 8 (lw2 (firstPower a)).toNat := by
  have h0 : 0 < (openPowers a).length := by rw [powers_len]; omega
  have e' : ∀ (xs : List E) (h : 0 < xs.length), xs[0] = xs.headD 0 := fun xs h ↦ match xs, h with
    | _ :: _, _ => rfl
  have e : (openPowers a)[0] = firstPower a := e' _ h0
  have h1 := es_word h h0 0
  have h2 := es_word h h0 1
  have h3 := es_word h h0 2
  rw [e] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 : MachineData} {d1 : DataMem} {k : Nat}
  {own : List (BitVec 64 × Nat)} {fs : List (Nat × Nat)} {f : Nat} {s : Sponge} {ws : List (Nat × Nat)} {s0 st st' : MachineState}
  {R : MachineState → Prop} {sb pt : BitVec 64 × Nat} {pw p : BitVec 64} {cb ct : Nat} {n : Nat}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Bag'" => Bag rt S σ T pool wp tb cell sc a m0 d1 (kbOf a pt ct pw)
local notation "Env'" => RingEnv rt S Sr σ T pool wp tb cell sc a m0 k

omit [Host] in
theorem taken_kb : ∀ b ∈ taken, b ∈ kbOf a pt ct pw := fun _ hb ↦ List.mem_append_left _ hb

omit [Host] in
theorem pw_kb : (pw, 24 * (a.rest.length + 1)) ∈ kbOf a pt ct pw := List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))

/-- The bytes of a held block as a source for a copy to the frame. -/
theorem blk_source (E : Env') (b : Bag' fs f σ' own s ws st.data) {e : BitVec 64 × Nat} (he : e ∈ own) {o x : Nat} (hx : x + n ≤ e.2) (h0 : 0 < n) (ho : o + n ≤ openFrame + 8) :
    (Mapped st.data.dmem (e.1 + BitVec.ofNat 64 x) n ∧ NoWrap (e.1 + BitVec.ofNat 64 x) n) ∧ Apart (slot m0 openFrame o) n (e.1 + BitVec.ofNat 64 x) n := by
  have h := (own_seen E.home (E.argsN (Nat.zero_le 16)) b.hold.kept he (k := e.2) (Nat.le_refl _) (by omega)).part (o := x) (k := n) hx h0
  refine ⟨⟨h.map, h.noWrap⟩, ?_⟩
  rw [← fb_slot]
  exact fr_seen E (by omega) h

theorem al_slot (E : Env') {N : Nat} {A : Cut2} {l : Label} {vs : List (BitVec 64)} {rs : List (BitVec 64 × Nat)} (hT : GotTmpl N S m0 A l vs rs st.data.dmem) (o : Nat) (h16 : o % 16 = 0) (h1 : o ≤ openFrame) :
    ((al o).1.eval (A.envAt k (ghosts m0 openFrame (gotAddr l :: vs)) st.data)).toNat < (al o).2 := by
  have h1 := al_ok E.home E.fits (o := o) h16 h1
  show (BinOp.apply .and .W64 ((Sym.ptr 0 ((o + 8 : Nat) : Int)).eval _) (BitVec.ofNat 64 15)).toNat < 1
  rw [slot_eval hT o]
  simpa [BinOp.apply, ext, low] using h1

/-- **From 1650 to 1703**: the new block, and the state's first copy, or the block was refused. -/
theorem to_block (E : Env') (b : Bag' [(13400, 4608)] openFrame σ' own s ((344, a.rest.length + 1) :: (352, pw.toNat) :: (360, a.rest.length + 1) :: startW a sb cb) st.data)
    (O : OneState a pt ct cb pw sb own st.data.dmem) (hpc : st.pc = Host.addrOf (k + 1650)) (hr : Reaches s0 st) {calls : List LibSite} (stop : ∀ st', StageStop (openStage k calls) s0 st' → R st')
    (cont : ∀ st' σ'' own' p, st'.pc = Host.addrOf (k + 1703) → Bag' [(13400, 4608)] openFrame σ'' own' s ((5248, a.point.length) :: (192, ct) :: (56, pt.1.toNat) :: newW a sb cb pw p) st'.data →
      NewBlock a pt ct pw p own' → sb ∈ own' → sb ≠ (p, 4656) → reg st'.data .r12 = sb.1 + 1560#64 → reg st'.data .r13 = slot m0 openFrame 5248 → reg st'.data .rbp = (Kraken.label! "memcpy").toBitVec →
      reg st'.data .rbx = pw → reg st'.data .r15 = 1#64 → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have H := E.home
  have hfew : a.rest.length + 1 < 2 ^ 32 := Nat.lt_of_le_of_lt E.few (by decide)
  have hpwl := own_live b.hold.kept (b.sub _ pw_kb)
  have hsbl := own_live b.hold.kept O.held
  have hsz : 1560 ≤ sb.2 := by rw [O.size.1]; exact Nat.le_mul_of_pos_right 1560 (Nat.pos_of_ne_zero O.size.2)
  have hcb : (BitVec.ofNat 64 cb).toNat = cb := ofNat_wd (b.get 232 rfl)
  have hpwn : (pw + BitVec.ofNat 64 24).toNat = pw.toNat + 24 := toNat_add_ofNat _ _ (by have := hpwl.2.2.2.2.2; simp only at this; omega)
  have hsbn : (sb.1 + BitVec.ofNat 64 1560).toNat = sb.1.toNat + 1560 := toNat_add_ofNat _ _ (by have := hsbl.2.2.2.2.2; omega)
  have T4 : GotTmpl 16 S m0 t4 "malloc" [0, BitVec.ofNat 64 (a.rest.length + 1), pw, BitVec.ofNat 64 cb, sb.1] [] st.data.dmem := .nil (by decide) rfl
  refine b.walk E (Nat.le_refl 16) T4 w4 hpc rfl rfl trivial ⟨fw_ok T4 b (v := a.rest.length + 1) rfl (ofNat_nat (by omega)), fw_ok T4 b (v := 1) rfl rfl, fw_ok T4 b (v := pw.toNat) rfl rfl, fw_ok T4 b (v := cb) rfl hcb,
    fw_ok T4 b (v := sb.1.toNat) rfl rfl, fw_ok T4 b (v := 1) rfl rfl, trivial⟩ ⟨got_base T4, trivial⟩ rfl trivial trivial ⟨trivial, rfl, trivial⟩ hr ⟨fun s1 hl1 _ ↦ ?_, fun s1 hl1 hr1 ↦ ?_, trivial⟩
  · -- There is a power for the ring claim.
    exfalso
    have hc : CmpOp.ult.apply .W64 (BitVec.ofNat 64 (a.rest.length + 1)) (BitVec.ofNat 64 1) = true := hl1.2.1.1
    rw [Checks.ult_lit (by omega) (by decide)] at hc
    have := of_decide_eq_true hc
    omega
  obtain ⟨b1, f1, o1⟩ := b.leaf (ws' := (344, a.rest.length + 1) :: (352, pw.toNat) :: (440, 2) :: baseW a) (fs' := [(13400, 4608)]) (f' := openFrame + 8) E (Nat.le_refl 16) T4 hl1
    [(0, 0, 8), (0, 48, 80), (0, 88, 112), (0, 152, 160), (0, 176, 184), (0, 232, 240)] (o := 0) (wo := [344, 352, 440, 16, 72, 216, 256, 280, 336, 18064, 128, 272])
    (by unfold startW; sub_words) (fun _ h ↦ h) rfl (by decide +kernel)
  have b1' : Bag' [(13400, 4608)] (openFrame + 8) σ' own s (blkW a sb cb pw) s1.data := by
    have w40 : OfrWord m0 40 4656 s1.data := leaf_ofr T4 hl1 40 (.lit 4656) (by decide +kernel) rfl rfl
    have w48 : OfrWord m0 48 cb s1.data := leaf_ofr T4 hl1 48 (.var 22) (by decide +kernel) rfl hcb
    have w88 : OfrWord m0 88 (sb.1.toNat + 1560) s1.data := leaf_ofr T4 hl1 88 (.bin .add .W64 (.var 23) (.lit 1560)) (by decide +kernel) (ProverAsm.Whir.X64.FoldRows.add64 _ _) hsbn
    have w80 : OfrWord m0 80 sb.1.toNat s1.data := leaf_ofr T4 hl1 80 (.var 23) (by decide +kernel) rfl rfl
    have w144 : OfrWord m0 144 (pw.toNat + 24) s1.data := leaf_ofr T4 hl1 144 (.bin .add .W64 (.var 21) (.lit 24)) (by decide +kernel) (ProverAsm.Whir.X64.FoldRows.add64 _ _) hpwn
    have w64 : OfrWord m0 64 3 s1.data := leaf_ofr T4 hl1 64 (.lit 3) (by decide +kernel) rfl rfl
    have w96 : OfrWord m0 96 pw.toNat s1.data := leaf_ofr T4 hl1 96 (.var 21) (by decide +kernel) rfl rfl
    have w168 : OfrWord m0 168 a.rest.length s1.data := leaf_ofr T4 hl1 168 (.bin .sub .W64 (.var 20) (.lit 1)) (by decide +kernel) (sub64 _ _) (by
      show (BitVec.ofNat 64 (a.rest.length + 1) - BitVec.ofNat 64 1).toNat = _
      rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
      exact ofNat_nat (by omega))
    exact (((((((((b1.word w64).word w96).word w144).word w168).word w80).word w88).word w48).word w40)).words (by unfold blkW powW; sub_words)
  have rg : ∀ (r : Reg64) (v : Sym) {x : BitVec 64}, w4.S1.reg r = some v → v.eval (t4.envAt k (ghosts m0 openFrame (gotAddr "malloc" :: [0, BitVec.ofNat 64 (a.rest.length + 1), pw, BitVec.ofNat 64 cb, sb.1])) st.data) = x → reg s1.data r = x :=
    fun r v x h hx ↦ (tmpl_reg hl1 h).trans hx
  have hdi : (reg s1.data .rdi).toNat = 4656 := by rw [rg .rdi (.lit 4656) (by decide +kernel) rfl]; rfl
  have h12 : reg s1.data .r12 = BitVec.ofNat 64 1 := rg .r12 (.lit 1) (by decide +kernel) rfl
  have h13 : reg s1.data .r13 = BitVec.ofNat 64 4656 := rg .r13 (.lit 4656) (by decide +kernel) rfl
  have h14 : reg s1.data .r14 = sb.1 := rg .r14 (.var 23) (by decide +kernel) rfl
  have O1 := O
  refine malloc_step H E.args E.mal E.size (by decide) (by decide) b1'.hold.kept hl1.2.2.1 hdi (by decide) hr1 fun s2 σ2 hpc2 hsp2 ⟨hsv, hfr, hos, hps⟩ hcr hr2 hres ↦ ?_
  rw [hl1.2.2.2] at hpc2
  obtain ⟨own2, hk2, hsub2, hnew⟩ : ∃ own2, CallKept rt S σ T pool wp tb cell sc openFrame taken a.ps m0 σ2 sc.lines own2 s2.data ∧ (∀ c ∈ own, c ∈ own2) ∧
      (reg s2.data .rax ≠ 0 → (reg s2.data .rax, 4656) ∈ own2 ∧ (reg s2.data .rax, 4656) ∉ own) := by
    rcases hres with ⟨h0, -, hk⟩ | ⟨-, -, hn, hk⟩
    · exact ⟨own, hk, fun _ h ↦ h, fun h ↦ absurd h0 h⟩
    · exact ⟨_, hk, fun _ h ↦ List.mem_cons_of_mem _ h, fun _ ↦ ⟨List.mem_cons_self, hn⟩⟩
  have b2 : Bag' [(13400, 4608)] openFrame σ2 own2 s (blkW a sb cb pw) s2.data :=
    b1'.next (b1'.hold.step hk2 (fun c hc ↦ hsub2 c (b1'.hold.taken c hc)) hfr (fun c hc ↦ hos c (b1'.hold.taken c hc)) hps (fun _ h ↦ h) rfl) (fun c hc ↦ hsub2 c (b1'.sub c hc)) hfr (fun c hc ↦ hos c (b1'.sub c hc))
      (fun _ h ↦ h) rfl
  have hsame := (Eqs.ofOwn (o1.trans hos) (p := sb.1) (n := 1560) (.inr ⟨sb, O.held, rfl, hsz⟩))
  have hw0 := (hsame.mono (by decide)).wordAt O.words.1
  have hw8 := (hsame.sub (by decide)).wordAt O.words.2.1
  have hw16 := (hsame.sub (by decide)).wordAt O.words.2.2
  have hct : (BitVec.ofNat 64 ct).toNat = ct := ofNat_wd hw0
  have T5 : GotTmpl 16 S m0 t5 "memcpy" [sb.1, reg s2.data .rax, pw, BitVec.ofNat 64 ct, pt.1] [(sb.1, 1560)] s2.data.dmem := .blk (Nat.le_refl 16) E b2 (by decide) (hsub2 _ O.held) hsz (by decide) rfl
  refine b2.walk E (Nat.le_refl 16) T5 w5 hpc2 rfl rfl ⟨rfl, (hsv .r12 rfl).trans h12, (hsv .r13 rfl).trans h13, ((hsv .r14 rfl).trans h14).trans (BitVec.add_zero _).symm, trivial⟩
    ⟨fw_ok T5 b2 (v := sb.1.toNat + 1560) rfl hsbn, fw_ok T5 b2 (v := pw.toNat) rfl rfl, ⟨rfl, by
      show WordAt _ (sb.1 + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 ct).toNat
      rw [hct, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hw0⟩, ⟨rfl, hw8⟩, trivial⟩ ⟨got_base T5, trivial⟩ rfl trivial trivial ⟨trivial, rfl, trivial⟩ (ProverAsm.Runtime.Reaches.refl s2)
    ⟨fun s3 hl3 hr3' ↦ ?_, fun s3 hl3 hr3' ↦ ?_, trivial⟩
  · -- The block was refused.
    have hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg s2.data .rax) (reg s2.data .rax)) (BitVec.ofNat 64 0) = true := hl3.2.1.1
    have h0 : reg s2.data .rax = 0 := of_decide_eq_true ((test_zero _).symm.trans hc)
    obtain ⟨b3, -, -⟩ := b2.leaf (ws' := []) (fs' := []) (f' := openFrame) E (Nat.le_refl 16) T5 hl3 [(0, 112, 120)] (o := 8) (wo := []) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) rfl (by decide +kernel)
    have T30 : GotTmpl 16 S m0 t30 "malloc" [] [] s3.data.dmem := .nil (by decide) rfl
    refine b3.walk E (Nat.le_refl 16) T30 w30 hl3.2.2 rfl rfl trivial trivial ⟨got_base T30, trivial⟩ rfl trivial trivial ⟨rfl, trivial⟩ hr3' ⟨fun s4 hl4 hcf ↦ .done _ (stop s4 ?_), trivial⟩
    exact malloc_refused (i := 1678) (by decide +kernel) hr1 hl1.2.2.1 hl1.2.2.2 hcr (hpc2.trans hl1.2.2.2.symm) hsp2 h0 hcf ⟨hl4.2.2.1, by rw [tmpl_reg hl4 (r := .rdi) (v := .lit 8) (by decide +kernel)]; exact (show BitVec.ofNat 64 8 ≠ 0 by decide), (hres.resolve_right fun h ↦ h.1 h0).2.1⟩
  have hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg s2.data .rax) (reg s2.data .rax)) (BitVec.ofNat 64 0) = false := hl3.2.1.1
  have h0 : reg s2.data .rax ≠ 0 := of_decide_eq_false ((test_zero _).symm.trans hc)
  have hr3 := hr2.trans hr3'
  obtain ⟨hp1, hp2⟩ := hnew h0
  obtain ⟨b3, f3, o3⟩ := b2.leaf (ws' := blkW a sb cb pw) (fs' := [(13400, 4608)]) (f' := openFrame + 8) E (Nat.le_refl 16) T5 hl3 [(0, 0, 8), (0, 32, 40), (0, 64, 72), (0, 112, 120), (0, 160, 168), (0, 200, 208)] (o := 0) (wo := blkO)
    (fun _ h ↦ h) (fun _ h ↦ h) rfl (by decide +kernel)
  generalize hp : reg s2.data .rax = p at *
  have b3' : Bag' [(13400, 4608)] (openFrame + 8) σ2 own2 s ((192, ct) :: (56, pt.1.toNat) :: newW a sb cb pw p) s3.data :=
    ((((b3.word (leaf_ofr T5 hl3 152 (.lit 1) (n := 1) (by decide +kernel) rfl rfl)).word (leaf_ofr T5 hl3 104 (.var 20) (n := p.toNat) (by decide +kernel) rfl rfl)).word (leaf_ofr T5 hl3 24 (.lit 0) (n := 0) (by decide +kernel) rfl rfl)).word
      (leaf_ofr T5 hl3 56 (.var 23) (n := pt.1.toNat) (by decide +kernel) rfl rfl)).word (leaf_ofr T5 hl3 192 (.var 22) (n := ct) (by decide +kernel) rfl hct)
  have hsrc := blk_source E b3' (hsub2 _ O.held) (x := 16) (n := 1544) (o := 5248) (by omega) (by decide) (by decide)
  refine b3'.copy (ws' := (192, ct) :: (56, pt.1.toNat) :: newW a sb cb pw p) (fs' := [(13400, 4608)]) (n := 1544) E (o := 5248) (D := sb.1 + BitVec.ofNat 64 16) (by decide) (by decide) hl3.2.2.1
    (leaf_slot T5 hl3 5248 (by decide +kernel)) (by rw [tmpl_reg hl3 (r := .rdx) (v := .lit 1544) (by decide +kernel)]; rfl) (tmpl_reg hl3 (r := .rsi) (v := .ptr 2 16) (by decide +kernel)) hsrc.1 hsrc.2
    (fun _ h ↦ h) (fun _ h ↦ h) (wo := 192 :: 56 :: newO) rfl (by decide +kernel) hr3 fun s4 hpc4 b4 _ _ hsv4 hcp4 hr4 ↦ ?_
  rw [hl3.2.2.2] at hpc4
  have rg3 : ∀ (r : Reg64) (v : Sym) {x : BitVec 64}, calleeSaved r = true → w5.S1.reg r = some v → v.eval (t5.envAt k (ghosts m0 openFrame (gotAddr "memcpy" :: [sb.1, p, pw, BitVec.ofNat 64 ct, pt.1])) s2.data) = x → reg s4.data r = x :=
    fun r v x hc h hx ↦ (hsv4 r hc).trans ((tmpl_reg hl3 h).trans hx)
  have h16 := ((Eqs.ofOwn (o3.sub hsub2) (p := sb.1) (n := 1560) (.inr ⟨sb, O.held, rfl, hsz⟩)).sub (o := 16) (k := 8) (by decide)).wordAt hw16
  have hlen : OfrWord m0 5248 a.point.length s4.data := by
    have h := word_copied (p := sb.1 + BitVec.ofNat 64 16) (q := slot m0 openFrame 5248) (n := 1544) (o := 0) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h16) (by decide) hcp4
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact h
  exact cont s4 σ2 own2 p hpc4 (b4.word hlen) ⟨hp1, fun hx ↦ hp2 (b.sub _ hx)⟩ (hsub2 _ O.held) (fun e ↦ hp2 (e ▸ O.held)) (rg3 .r12 (.ptr 2 1560) rfl (by decide +kernel) rfl)
    ((hsv4 .r13 rfl).trans (leaf_slot T5 hl3 5248 (by decide +kernel))) (rg3 .rbp (.label "memcpy") rfl (by decide +kernel) rfl) (rg3 .rbx (.var 21) rfl (by decide +kernel) rfl) (rg3 .r15 (.lit 1) rfl (by decide +kernel) rfl) hr4

/-- **From 1703 to 1760**: the state's other copies, the first power's words, and the transposition's start. XMM5 has the reduction's table; its value has no use before directive 1842. -/
theorem to_slices (E : Env') (B : Base a m0 pt ct pw d1) (b : Bag' [(13400, 4608)] openFrame σ' own s ((5248, a.point.length) :: (192, ct) :: (56, pt.1.toNat) :: newW a sb cb pw p) st.data)
    (hct : (BitVec.ofNat 64 ct).toNat = ct) {q : BitVec 64} (h12 : reg st.data .r12 = q) (h13 : reg st.data .r13 = slot m0 openFrame 5248) (hbp : reg st.data .rbp = (Kraken.label! "memcpy").toBitVec) (hbx : reg st.data .rbx = pw)
    (h15 : reg st.data .r15 = 1#64) (hpc : st.pc = Host.addrOf (k + 1703)) (hr : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 1760) → Bag' [(13400, 4608)] openFrame σ' own s
        ((192, (lw0 (firstPower a)).toNat) :: (200, (lw1 (firstPower a)).toNat) :: (10280, ct) :: (10288, pt.1.toNat) :: (10296, a.point.length) :: (32, pw.toNat + 24) :: newW a sb cb pw p) st'.data →
      reg st'.data .rax = 0#64 → reg st'.data .rcx = 0#64 → reg st'.data .r12 = 1#64 → reg st'.data .r13 = lw2 (firstPower a) → reg st'.data .r14 = q →
      reg st'.data .rbp = (Kraken.label! "memcpy").toBitVec → reg st'.data .r15 = 1#64 → (∃ (env : Sym.Env) (x y : Sym), VecOk env [x, y] (st'.data.zmms.get512 .mm5)) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have H := E.home
  have hpwl := own_live b.hold.kept (b.sub _ pw_kb)
  have hpwn : (pw + BitVec.ofNat 64 24).toNat = pw.toNat + 24 := toNat_add_ofNat _ _ (by have := hpwl.2.2.2.2.2; simp only at this; omega)
  have T6 : GotTmpl 16 S m0 t6 "memcpy" [q, pw] [] st.data.dmem := .nil (by decide) rfl
  refine b.walk E (Nat.le_refl 16) T6 w6 hpc rfl rfl ⟨h12, h13.trans (slot_eval T6 5248).symm, hbp, hbx, trivial⟩ trivial ⟨got_base T6, trivial⟩ rfl trivial trivial ⟨rfl, trivial⟩ hr ⟨fun s1 hl1 hr1 ↦ ?_, trivial⟩
  obtain ⟨b1, -, -⟩ := b.leaf (ws' := (5248, a.point.length) :: (192, ct) :: (56, pt.1.toNat) :: newW a sb cb pw p) (fs' := [(13400, 4608)]) (f' := openFrame + 8) E (Nat.le_refl 16) T6 hl1 [(0, 0, 8)] (o := 0) (wo := 5248 :: 192 :: 56 :: newO)
    (fun _ h ↦ h) (fun _ h ↦ h) rfl (by decide +kernel)
  refine b1.copy (ws' := (192, ct) :: (56, pt.1.toNat) :: newW a sb cb pw p) (fs' := [(13400, 4608)]) (n := 1544) E (o := 640) (D := slot m0 openFrame 5248) (by decide) (by decide) hl1.2.2.1
    (leaf_slot T6 hl1 640 (by decide +kernel)) (by rw [tmpl_reg hl1 (r := .rdx) (v := .lit 1544) (by decide +kernel)]; rfl) (leaf_slot T6 hl1 5248 (by decide +kernel)) (slot_map E b1.hold.kept (by decide))
    (slot_apart E (by decide) (by decide) (by decide)) (by sub_words) (fun _ h ↦ h) (wo := 192 :: 56 :: newO) rfl (by decide +kernel) hr1 fun s2 hpc2 b2 _ _ hsv2 hcp2 hr2 ↦ ?_
  rw [hl1.2.2.2] at hpc2
  have hl640 : OfrWord m0 640 a.point.length s2.data := by
    have h := word_copied (n := 1544) (o := 0) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact b1.get 5248 rfl) (by decide) hcp2
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact h
  -- The first power.
  obtain ⟨p0, p1, p2⟩ := first_words ((Eqs.ofOwn b2.same (.inr ⟨_, pw_kb, rfl, Nat.le_refl _⟩)).mono (by rw [powers_len]) |>.es B.powers)
  have T7 : GotTmpl 16 S m0 t7 "memcpy" [pw, lw0 (firstPower a), lw1 (firstPower a), lw2 (firstPower a), q] [(pw, 24)] s2.data.dmem :=
    .blk (e := (pw, 24 * (a.rest.length + 1))) (Nat.le_refl 16) E b2 (by decide) (b2.sub _ pw_kb) (by show 24 ≤ 24 * _; omega) (by decide) rfl
  have b2' := b2.word hl640
  have hq2 : reg s2.data .r14 = q := (hsv2 .r14 rfl).trans (tmpl_reg hl1 (r := .r14) (v := .var 19) (by decide +kernel))
  have hb2 : reg s2.data .rbx = pw := (hsv2 .rbx rfl).trans (tmpl_reg hl1 (r := .rbx) (v := .var 20) (by decide +kernel))
  refine b2'.walk E (Nat.le_refl 16) T7 w7 hpc2 rfl rfl ⟨(hsv2 .rbp rfl).trans (tmpl_reg hl1 (r := .rbp) (v := .label "memcpy") (by decide +kernel)), hb2.trans (BitVec.add_zero pw).symm, hq2, trivial⟩
    ⟨fw_ok T7 b2' (v := pw.toNat) rfl (congrArg BitVec.toNat (BitVec.add_zero _)), fw_ok T7 b2' (v := 3) rfl rfl, fw_ok T7 b2' (v := 0) rfl rfl, ⟨rfl, p0⟩, ⟨rfl, p1⟩, ⟨rfl, p2⟩, trivial⟩
    ⟨got_base T7, trivial⟩ rfl trivial ⟨al_slot E T7 5248 (by decide) (by decide), trivial⟩ ⟨rfl, trivial⟩ hr2 ⟨fun s3 hl3 hr3 ↦ ?_, trivial⟩
  obtain ⟨b3, -, -⟩ := b2'.leaf (ws' := (640, a.point.length) :: (192, ct) :: (56, pt.1.toNat) :: newW a sb cb pw p) (fs' := [(13400, 4608)]) (f' := openFrame + 8) E (Nat.le_refl 16) T7 hl3
    [(0, 0, 8), (0, 40, 48), (0, 5256, 5280), (0, 11848, 11872)] (o := 0) (wo := 640 :: 192 :: 56 :: newO) (fun _ h ↦ h) (fun _ h ↦ h) rfl (by decide +kernel)
  have b3' := (((b3.word (leaf_ofr T7 hl3 32 (.ptr 2 24) (n := pw.toNat + 24) (by decide +kernel) rfl hpwn)).word (leaf_ofr T7 hl3 11840 (.var 20) (n := (lw0 (firstPower a)).toNat) (by decide +kernel) rfl rfl)).word
    (leaf_ofr T7 hl3 11848 (.var 21) (n := (lw1 (firstPower a)).toNat) (by decide +kernel) rfl rfl)).word (leaf_ofr T7 hl3 11856 (.var 22) (n := (lw2 (firstPower a)).toNat) (by decide +kernel) rfl rfl)
  refine b3'.copy (ws' := (11856, (lw2 (firstPower a)).toNat) :: (11848, (lw1 (firstPower a)).toNat) :: (11840, (lw0 (firstPower a)).toNat) :: (32, pw.toNat + 24) :: (192, ct) :: (56, pt.1.toNat) :: newW a sb cb pw p)
    (fs' := [(13400, 4608)]) (n := 1544) E (o := 10296) (D := slot m0 openFrame 640) (by decide) (by decide) hl3.2.2.1
    (leaf_slot T7 hl3 10296 (by decide +kernel)) (by rw [tmpl_reg hl3 (r := .rdx) (v := .lit 1544) (by decide +kernel)]; rfl) (leaf_slot T7 hl3 640 (by decide +kernel)) (slot_map E b3.hold.kept (by decide))
    (slot_apart E (by decide) (by decide) (by decide)) (by sub_words) (fun _ h ↦ h) (wo := 11856 :: 11848 :: 11840 :: 32 :: 192 :: 56 :: newO) rfl (by decide +kernel) hr3 fun s4 hpc4 b4 _ _ hsv4 hcp4 hr4 ↦ ?_
  rw [hl3.2.2.2] at hpc4
  have hl10296 : OfrWord m0 10296 a.point.length s4.data := by
    have h := word_copied (n := 1544) (o := 0) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact b3.get 640 rfl) (by decide) hcp4
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact h
  have b4' := b4.word hl10296
  have T8 : GotTmpl 16 S m0 t8 "memset" [BitVec.ofNat 64 ct, pt.1, lw0 (firstPower a), lw1 (firstPower a), lw2 (firstPower a)] [] s4.data.dmem := .nil (by decide) rfl
  refine b4'.walk E (Nat.le_refl 16) T8 w8 hpc4 rfl rfl trivial ⟨fw_ok T8 b4' (v := ct) rfl hct, fw_ok T8 b4' (v := pt.1.toNat) rfl rfl, fw_ok T8 b4' (v := (lw0 (firstPower a)).toNat) rfl rfl, fw_ok T8 b4' (v := (lw1 (firstPower a)).toNat) rfl rfl,
    fw_ok T8 b4' (v := (lw2 (firstPower a)).toNat) rfl rfl, trivial⟩ ⟨got_base T8, trivial⟩ rfl trivial ⟨al_slot E T8 192 (by decide) (by decide), trivial⟩ ⟨rfl, trivial⟩ hr4 ⟨fun s5 hl5 hr5 ↦ ?_, trivial⟩
  obtain ⟨b5, -, -⟩ := b4'.leaf (ws' := (10296, a.point.length) :: (32, pw.toNat + 24) :: newW a sb cb pw p) (fs' := [(13400, 4608)]) (f' := openFrame + 8) E (Nat.le_refl 16) T8 hl5
    [(0, 0, 8), (0, 200, 216), (0, 10288, 10304)] (o := 0) (wo := 10296 :: 32 :: newO) (by sub_words) (fun _ h ↦ h) rfl (by decide +kernel)
  have b5' := (((b5.word (leaf_ofr T8 hl5 10288 (.var 20) (n := pt.1.toNat) (by decide +kernel) rfl rfl)).word (leaf_ofr T8 hl5 10280 (.var 19) (n := ct) (by decide +kernel) rfl hct)).word
    (leaf_ofr T8 hl5 200 (.var 22) (n := (lw1 (firstPower a)).toNat) (by decide +kernel) rfl rfl)).word (leaf_ofr T8 hl5 192 (.var 21) (n := (lw0 (firstPower a)).toNat) (by decide +kernel) rfl rfl)
  refine b5'.fill (ws' := (192, (lw0 (firstPower a)).toNat) :: (200, (lw1 (firstPower a)).toNat) :: (10280, ct) :: (10288, pt.1.toNat) :: (10296, a.point.length) :: (32, pw.toNat + 24) :: newW a sb cb pw p)
    (fs' := [(13400, 4608)]) (n := 1536) E (o := 11864) (by decide) (by decide) hl5.2.2.1 (leaf_slot T8 hl5 11864 (by decide +kernel)) (by rw [tmpl_reg hl5 (r := .rdx) (v := .lit 1536) (by decide +kernel)]; rfl)
    (tmpl_reg hl5 (r := .rsi) (v := .lit 0) (by decide +kernel)) (fun _ h ↦ h) (fun _ h ↦ h) (wo := 192 :: 200 :: 10280 :: 10288 :: 10296 :: 32 :: newO) rfl (by decide +kernel) hr5 fun s6 hpc6 b6 _ hsv6 hr6 ↦ ?_
  rw [hl5.2.2.2] at hpc6
  have hro : (addrOf ".LCPI648_0", 16) ∈ openReadOnly := List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(".LCPI648_0", shuffleA), List.mem_append_left _ List.mem_cons_self, rfl⟩))
  obtain ⟨g1, g2⟩ := table_seen E b6 hro (show 0 < 16 by decide)
  have T9 : GotTmpl 0 S m0 t9 "memcpy" [addrOf ".LCPI648_0"] [(addrOf ".LCPI648_0", 16)] s6.data.dmem := .one (by decide) rfl g1 (g2 _ (by decide))
  have hal : (addrOf ".LCPI648_0").toNat % 16 = 0 := ((Ring.tables_at E.pre).2.1 (".LCPI648_0", shuffleA) (List.mem_append_left _ List.mem_cons_self)).1.2
  refine b6.walk E (Nat.zero_le 16) T9 w9 hpc6 rfl rfl trivial trivial ⟨got_base T9, rfl, trivial⟩ rfl trivial ⟨?_, trivial⟩ ⟨trivial, trivial⟩ hr6 ⟨fun s7 hl7 hr7 ↦ ?_, trivial⟩
  · show (BinOp.apply .and .W64 (addrOf ".LCPI648_0" + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, ProverAsm.Whir.X64.FoldRows.and15_toNat, hal]
    decide
  obtain ⟨b7, -, -⟩ := b6.leaf (ws' := (192, (lw0 (firstPower a)).toNat) :: (200, (lw1 (firstPower a)).toNat) :: (10280, ct) :: (10288, pt.1.toNat) :: (10296, a.point.length) :: (32, pw.toNat + 24) :: newW a sb cb pw p)
    (fs' := [(13400, 4608)]) (f' := openFrame) E (Nat.zero_le 16) T9 hl7 [] (o := 8) (wo := 192 :: 200 :: 10280 :: 10288 :: 10296 :: 32 :: newO) (fun _ h ↦ h) (fun _ h ↦ h) rfl (by decide +kernel)
  have r9 : ∀ r, w9.S0.reg r = some (.reg r) → reg s7.data r = reg s6.data r := fun r h ↦ tmpl_reg hl7 h
  have back : ∀ r, calleeSaved r = true → w9.S0.reg r = some (.reg r) → reg s7.data r = reg s5.data r := fun r hc h ↦ (r9 r h).trans (hsv6 r hc)
  have c5 : ∀ r, calleeSaved r = true → w8.S0.reg r = some (.reg r) → reg s5.data r = reg s3.data r := fun r hc h ↦ (tmpl_reg hl5 h).trans (hsv4 r hc)
  exact cont s7 hl7.2.2 b7 (tmpl_reg hl7 (r := .rax) (v := .lit 0) (by decide +kernel)) (tmpl_reg hl7 (r := .rcx) (v := .lit 0) (by decide +kernel))
    (((back .r12 rfl (by decide +kernel)).trans (c5 .r12 rfl (by decide +kernel))).trans (tmpl_reg hl3 (r := .r12) (v := .lit 1) (by decide +kernel)))
    ((back .r13 rfl (by decide +kernel)).trans (tmpl_reg hl5 (r := .r13) (v := .var 23) (by decide +kernel)))
    (((back .r14 rfl (by decide +kernel)).trans (c5 .r14 rfl (by decide +kernel))).trans (tmpl_reg hl3 (r := .r14) (v := .var 23) (by decide +kernel)))
    (((back .rbp rfl (by decide +kernel)).trans (c5 .rbp rfl (by decide +kernel))).trans (tmpl_reg hl3 (r := .rbp) (v := .label "memcpy") (by decide +kernel)))
    (((((back .r15 rfl (by decide +kernel)).trans (c5 .r15 rfl (by decide +kernel))).trans (tmpl_reg hl3 (r := .r15) (v := .reg .r15) (by decide +kernel))).trans (hsv2 .r15 rfl)).trans
      ((tmpl_reg hl1 (r := .r15) (v := .reg .r15) (by decide +kernel)).trans h15))
    ⟨_, _, _, hl7.1.vregs .mm5 [.load 2 0 8, .load 2 8 8] (by decide +kernel)⟩ hr7

end

#guard_axioms to_block
#guard_axioms to_slices

end

end ProverAsm.Whir.Open.Target
