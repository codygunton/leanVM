module

public import ProverAsm.Whir.Rec.OpenFirst.PathFree
import all ProverAsm.Whir.Rec.OpenFirst.PathFreeWalks
import ProverAsm.Heavy

/-!
# The openings of level 0: the frees at its end (x86-64)

- `frees_lists`: from directive 4299 to 4313, the blocks of the known nodes, of the local tree and of the groups.
- `frees_data`: from 4317, where `add_merkle_opening` returned, to 4357, the blocks of the stack's commitment and of the opened groups' rows.
- `frees_last`: from 4357 to block `_712`, the block of the positions, and the words that the next part starts with.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit
open ProverAsm.Whir.Rec.Rounds (rg off_stack)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The values of the variables of a walk without a call: the frame's base, one register, one word. -/
def g1 (b r w : BitVec 64) (j : Nat) : BitVec 64 := if j = 17 then b else if j = 18 then r else w

/-- The ranges that the frees from 4317 on write. -/
def lim224 : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 232, 240)]
def lim662 : List (Nat × Nat × Nat) := [(0, 456, 464), (0, 568, 576), (0, 672, 680)]

/-- R12 and R15 as they were. -/
def same12 (S : SState) : Bool := rg S .r12 (.reg .r12) && rg S .r15 (.reg .r15)
/-- RSP, RBX and R14 as they were, and no write but those of `lim`. -/
def still (S : SState) (lim : List (Nat × Nat × Nat)) (b e : NativeRustcX64.Sym) : Bool := writesWithin S lim && (rg S .rsp (.ptr 0 (8 : Nat)) && (rg S .rbx b && rg S .r14 e))

end

/-! ## The leaves -/

public theorem one_tB (i : Nat) (regs : List (Reg64 × NativeRustcX64.Sym)) (us : List Nat) (ret : Nat) : OneRegion (tB i [] regs us [] [] [] false ret) recFrame 8 :=
  ⟨rfl, rfl, rfl, ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil⟩, rfl, rfl, fun w hw ↦ by
    have hw : w ∈ (us.map fun o ↦ fw o (.var (1000 + o))) ++ [] := hw
    rw [List.append_nil] at hw
    obtain ⟨o, -, rfl⟩ := List.mem_map.mp hw
    exact ⟨rfl, rfl, Nat.le_add_left _ _⟩⟩

theorem ok_4299 : dropOk f4299.S0 f4299.S1 [(0, 0, 8)] [] = true ∧ f4299.S1.reg .rdi = some (.reg .rbp) ∧ rg f4299.S0 .r15 (.reg .r15) = true ∧ rg f4299.S1 .r15 (.reg .r15) = true := by decide +kernel
theorem ok_4303 : dropOk f4303.S0 f4303.S1 [(0, 0, 8)] [] = true ∧ f4303.S1.reg .rdi = some (.var 20) ∧ rg f4303.S0 .r15 (.reg .r15) = true ∧ rg f4303.S1 .r15 (.reg .r15) = true := by decide +kernel
theorem ok_4308 : dropOk f4308.S0 f4308.S1 [(0, 0, 8)] [] = true ∧ f4308.S1.reg .rdi = some (.var 20) ∧ rg f4308.S0 .r15 (.reg .r15) = true ∧ rg f4308.S1 .r15 (.reg .r15) = true := by decide +kernel
/-- The walk to the call of `add_merkle_opening`. -/
public theorem ok_4313 : writesWithin f4313.S0 [(0, 0, 8)] = true ∧ f4313.S0.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ f4313.S0.reg .rdi = some (.var 18) ∧ f4313.S0.reg .rsi = some (.ptr 0 (960 + 8 : Nat)) ∧
    f4313.S0.reg .rbx = some (.reg .rbx) ∧ f4313.S0.reg .r14 = some (.reg .r14) := by decide +kernel
theorem ok_4317 : dropOk f4317.S0 f4317.S1 [(0, 0, 8)] [(224, 232)] = true ∧ f4317.S1.reg .rdi = some (.var 20) := by decide +kernel
theorem ok_4321 : dropOk f4321.S0 f4321.S1 [(0, 0, 8)] [(224, 232)] = true ∧ f4321.S1.reg .rdi = some (.var 20) ∧ rg f4321.S0 .r12 (.lit 1) = true ∧ rg f4321.S1 .r12 (.lit 1) = true ∧
    rg f4321.S0 .r15 (.ptr 0 (3136 + 8 : Nat)) = true ∧ rg f4321.S1 .r15 (.ptr 0 (3136 + 8 : Nat)) = true := by decide +kernel

theorem ok_4328 : (still f4328.S0 [] (.var 18) (.reg .r14) && same12 f4328.S0) = true ∧ (still f4328.S1 [] (.var 18) (.reg .r14) && same12 f4328.S1) = true := by decide +kernel
theorem ok_4333 : dropOk f4333.S0 f4333.S1 [(0, 0, 8)] [(224, 232)] = true ∧ f4333.S1.reg .rdi = some (.var 20) ∧ (same12 f4333.S0 && same12 f4333.S1) = true := by decide +kernel
theorem ok_4338 : dropOk f4338.S0 f4338.S1 [(0, 0, 8)] [(224, 232)] = true ∧ f4338.S1.reg .rdi = some (.var 20) ∧ (same12 f4338.S0 && same12 f4338.S1) = true := by decide +kernel
theorem ok_4343 : dropOk f4343.S0 f4343.S1 [(0, 0, 8)] [(224, 232)] = true ∧ f4343.S1.reg .rdi = some (.var 20) ∧ (same12 f4343.S0 && same12 f4343.S1) = true := by decide +kernel
theorem ok_4348 : (still f4348.S0 [] (.reg .rbx) (.var 1152) && same12 f4348.S0) = true := by decide +kernel
theorem ok_4349 : dropOk f4349.S0 f4349.S1 lim224 [(224, 232)] = true ∧ f4349.S1.reg .rdi = some (.var 20) ∧ (same12 f4349.S0 && same12 f4349.S1) = true ∧ (rg f4349.S0 .r13 (.var 21) && rg f4349.S1 .r13 (.var 21)) = true ∧
    (hasWord p4349 f4349.S0 0 (224 + 8) (.var 22) && hasWord p4349 f4349.S1 0 (224 + 8) (.var 22)) = true := by decide +kernel
theorem ok_4357 : dropOk f4357.S0 f4357.S1 [(0, 0, 8)] [] = true ∧ f4357.S1.reg .rdi = some (.var 20) ∧ (same12 f4357.S0 && same12 f4357.S1) = true ∧ (rg f4357.S0 .r13 (.reg .r13) && rg f4357.S1 .r13 (.reg .r13)) = true := by decide +kernel
theorem ok_4362 : (still f4362.S0 lim662 (.reg .rbx) (.reg .r14) && same12 f4362.S0) = true ∧ rg f4362.S0 .r13 (.reg .r13) = true ∧ hasWord p4362 f4362.S0 0 (448 + 8) (.lit 0) = true ∧
    hasWord p4362 f4362.S0 0 (560 + 8) (.lit 0) = true ∧ hasWord p4362 f4362.S0 0 (664 + 8) (.lit 8) = true := by decide +kernel

private theorem rgv {S : SState} {r : Reg64} {v : NativeRustcX64.Sym} (h : rg S r v = true) : S.reg r = some v := by simpa [rg] using h
private theorem two {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by simpa using h

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ1 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {m0 mA : MachineData} {k : Nat} {s0 st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {L : List (Nat × Nat)} {R : MachineState → Prop}

/-- **What stays at a leaf without a call.** -/
theorem Drop.leaf (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) {own : List (BitVec 64 × Nat)}
    (h : Drop rt S σ T pool wp tb cell sc blocks ps m0 lines mA L own σ1 st.data) {A : Cut2} (hA : OneRegion A recFrame 8) {g : Nat → BitVec 64} (hg : g 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) {lf : Leaf} {st' : MachineState}
    (hl : lf.Holds (A.envAt k g st.data) k st') {lim : List (Nat × Nat × Nat)} {b e : NativeRustcX64.Sym} (hok : still lf.S lim b e = true) (hlim : frameLim recFrame lim = true) (hL : within (frOf lim) L = true)
    (hb : b.eval (A.envAt k g st.data) = reg st.data .rbx) (he : e.eval (A.envAt k g st.data) = reg st.data .r14) :
    Drop rt S σ T pool wp tb cell sc blocks ps m0 lines mA L own σ1 st'.data ∧ FrSame m0 recFrame (recFrame + 8 + 8) (frOf lim) st.data.dmem st'.data.dmem := by
  have hfr : recFrame = 7816 := rfl
  obtain ⟨w, o1⟩ := two hok
  obtain ⟨o1, o2⟩ := two o1
  obtain ⟨o2, o3⟩ := two o2
  obtain ⟨hk1, hf1, hx1⟩ := frame_leaf (f' := recFrame) (o := 8) H hAr h.kept (by omega) hS hA hg hl (rgv o1) (by omega) w hlim
  exact ⟨h.step hk1 hf1 hL (ownSame_off hx1 (off_stack H h.kept)) (fun _ h ↦ h) ((leaf_reg hl (rgv o2)).trans hb) ((leaf_reg hl (rgv o3)).trans he), hf1⟩

variable (hp : Placed recCode k) (hfree : FreeSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8)
include hp hfree hSr H hAr

/-- **The lists of the opening are freed.** -/
theorem frees_lists {own' : List (BitVec 64 × Nat)} {nq nl ng c1 c2 c3 : Nat} {sp lp gs : BitVec 64}
    (h : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ1 lines (optB c1 sp nq ++ (optB c2 lp nl ++ (optB c3 gs ng ++ own'))) st.data) (hpc : st.pc = Host.addrOf (k + 4299)) (hr : Reaches s0 st)
    (hbp : reg st.data .rbp = sp) (w1 : FrWord m0 80 c1 st.data) (w2 : FrWord m0 120 c2 st.data) (w2p : FrWord m0 168 lp.toNat st.data) (w3 : FrWord m0 792 c3 st.data) (w3p : FrWord m0 200 gs.toNat st.data)
    (cont : ∀ st' σ', st'.pc = Host.addrOf (k + 4313) → Drop rt S σ T pool wp tb cell sc blocks ps m0 lines st.data [] own' σ' st'.data → reg st'.data .r15 = reg st.data .r15 → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨a1, a2, a3, a4⟩ := ok_4299
  refine drop_opt hp hfree hSr H hAr (Drop.start h) (i := 4299) (os := []) (vals := []) f4299 hpc hr w1 rfl trivial (by decide) a1 a2 hbp fun st1 σ1 hpc1 h1 r1 _ hr1 ↦ ?_
  rw [ite_self] at hpc1
  obtain ⟨b1, b2, b3, b4⟩ := ok_4303
  refine drop_opt hp hfree hSr H hAr h1 (i := 4303) (os := [168]) (vals := [lp]) f4303 hpc1 hr1 w2 rfl ⟨w2p, trivial⟩ (by decide) b1 b2 rfl fun st2 σ2 hpc2 h2 r2 _ hr2 ↦ ?_
  rw [ite_self] at hpc2
  obtain ⟨c1, c2, c3, c4⟩ := ok_4308
  refine drop_opt hp hfree hSr H hAr h2 (i := 4308) (os := [200]) (vals := [gs]) f4308 hpc2 hr2 w3 rfl ⟨w3p, trivial⟩ (by decide) c1 c2 rfl fun st3 σ3 hpc3 h3 r3 _ hr3 ↦ ?_
  rw [ite_self] at hpc3
  exact cont st3 σ3 hpc3 h3 ((r3 _ _ rfl c3 c4).trans ((r2 _ _ rfl b3 b4).trans (r1 _ _ rfl a3 a4))) hr3

/-- **The blocks of the positions are freed**, and the words of the next part are set. -/
theorem frees_last {own' : List (BitVec 64 × Nat)} {n c : Nat} {gp : BitVec 64} (h : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ1 lines (optB c gp n ++ own') st.data) (hpc : st.pc = Host.addrOf (k + 4357)) (hr : Reaches s0 st)
    (w : FrWord m0 336 c st.data) (wp' : FrWord m0 344 gp.toNat st.data)
    (cont : ∀ st' σ', st'.pc = Host.addrOf (k + 4367) → CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines own' st'.data → FrSame m0 recFrame (recFrame + 8 + 8) (frOf lim662) st.data.dmem st'.data.dmem →
      OwnSame ((ps, proverStateBytes) :: own') st.data.dmem st'.data.dmem → (∀ r ∈ [Reg64.r12, .r13, .r14, .r15], reg st'.data r = reg st.data r) → FrWord m0 448 0 st'.data → FrWord m0 560 0 st'.data → FrWord m0 664 8 st'.data →
      Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  obtain ⟨a1, a2, a3, a4⟩ := ok_4357
  refine drop_opt hp hfree hSr H hAr (Drop.start (L := []) h) (i := 4357) (os := [344]) (vals := [gp]) f4357 hpc hr w rfl ⟨wp', trivial⟩ (by decide) a1 a2 rfl fun st1 σ1 hpc1 h1 r1 _ hr1 ↦ ?_
  rw [ite_self] at hpc1
  have hg : g1 (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) 0 0 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
  have hA := one_tB 4362 [] [] 0
  refine frame_walk H hAr h1.kept (by omega) hp f4362 hA hg hpc1 (fun p hp' ↦ ?_) (fun w hw ↦ absurd hw List.not_mem_nil) ⟨trivial, trivial⟩ hr1 ⟨fun st2 hl2 hr2 ↦ ?_, trivial⟩
  · obtain rfl := List.mem_singleton.mp hp'
    refine h1.kept.rsp.trans ((ptr_slot hA hg 0).trans ?_).symm
    simp [slot]
  obtain ⟨b1, b2, b3, b4, b5⟩ := ok_4362
  obtain ⟨b0, b1⟩ := two b1
  have h1' : Drop rt S σ T pool wp tb cell sc blocks ps m0 lines st.data (frOf lim662) own' σ1 st1.data := ⟨h1.kept, h1.frame.mono rfl, h1.same, h1.rbx, h1.r14⟩
  obtain ⟨h2, hf2⟩ := h1'.leaf H hAr (by omega) hA hg hl2 b0 (by decide) (by decide) rfl rfl
  obtain ⟨⟨s1, s2⟩, s3, s4⟩ := And.intro (two (two a3).1) (two (two a3).2)
  obtain ⟨t1, t2⟩ := two a4
  obtain ⟨u1, u2⟩ := two b1
  refine cont st2 σ1 hl2.2.2 h2.kept h2.frame h2.same (fun r hr ↦ ?_) (leaf_fr hA hg hl2 b3) (leaf_fr hA hg hl2 b4) (leaf_fr hA hg hl2 b5) hr2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact (leaf_reg hl2 (rgv u1)).trans (r1 _ _ rfl s1 s3)
  · exact (leaf_reg hl2 (rgv b2)).trans (r1 _ _ rfl t1 t2)
  · exact h2.r14
  · exact (leaf_reg hl2 (rgv u2)).trans (r1 _ _ rfl s2 s4)

/-- **The blocks of the stack's commitment are freed**, of a codeword with the tag `t`, and the opened groups' rows. Directives 4324 and 4323 set R12 and R15, 4350 to 4352 set R13 and word 224. -/
theorem frees_data {own' : List (BitVec 64 × Nat)} {n1 n2 n3 n4 n5 n6 c1 c2 c3 c4 c5 c6 t cap : Nat} {p1 p2 p3 p4 p5 p6 vp : BitVec 64}
    (h : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ1 lines
      (optB c1 p1 n1 ++ (optB c2 p2 n2 ++ (optB (if t = 2 then 0 else c3) p3 n3 ++ (optB c4 p4 n4 ++ (optB c5 p5 n5 ++ (optB c6 p6 n6 ++ own')))))) st.data) (hpc : st.pc = Host.addrOf (k + 4317)) (hr : Reaches s0 st)
    (ht : t < 3) (hbx : reg st.data .rbx = BitVec.ofNat 64 t) (w1 : FrWord m0 912 c1 st.data) (w1p : FrWord m0 816 p1.toNat st.data) (w2 : FrWord m0 896 c2 st.data) (w2p : FrWord m0 824 p2.toNat st.data)
    (w3 : FrWord m0 592 c3 st.data) (w3p : FrWord m0 808 p3.toNat st.data) (w4 : FrWord m0 904 c4 st.data) (w4p : FrWord m0 208 p4.toNat st.data) (w5 : FrWord m0 448 c5 st.data) (w5p : FrWord m0 664 p5.toNat st.data)
    (w6 : FrWord m0 256 c6 st.data) (w6p : FrWord m0 264 p6.toNat st.data) (w7 : FrWord m0 136 cap st.data) (w8 : FrWord m0 144 vp.toNat st.data) (w9 : FrWord m0 152 (reg st.data .r14).toNat st.data)
    (cont : ∀ st' σ', st'.pc = Host.addrOf (k + 4357) → Drop rt S σ T pool wp tb cell sc blocks ps m0 lines st.data [(224, 232)] own' σ' st'.data → reg st'.data .r12 = 1 → reg st'.data .r15 = fr m0 3136 →
      (reg st'.data .r13).toNat = cap → FrWord m0 224 vp.toNat st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have g17 : ∀ r w, g1 (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) r w 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := fun _ _ ↦ rfl
  have hcap : cap < 2 ^ 64 := w7.2 ▸ ProverX64V3Clmul.Whir.Open.word_lt _ _
  obtain ⟨a1, a2⟩ := ok_4317
  refine drop_opt hp hfree hSr H hAr (Drop.start (L := [(224, 232)]) h) (i := 4317) (os := [816]) (vals := [p1]) f4317 hpc hr w1 rfl ⟨w1p, trivial⟩ (by decide) a1 a2 rfl fun st1 σ1 hpc1 h1 _ _ hr1 ↦ ?_
  rw [ite_self] at hpc1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ok_4321
  refine drop_opt hp hfree hSr H hAr h1 (i := 4321) (os := [824]) (vals := [p2]) f4321 hpc1 hr1 w2 rfl ⟨w2p, trivial⟩ (by decide) b1 b2 rfl fun st2 σ2 hpc2 h2 r2 _ hr2 ↦ ?_
  rw [ite_self] at hpc2
  have e12 : reg st2.data .r12 = 1 := r2 _ _ rfl b3 b4
  have e15 : reg st2.data .r15 = fr m0 3136 := (r2 _ _ rfl b5 b6).trans (wide_ptr (m0 := m0) (F := recFrame) (A := tF 4321 4328 896 [824]) (g := dg m0 c2 [p2]) (k := k) (es := [(gotAddr "free", 8)]) rfl 3136)
  -- The codeword's words, by its tag.
  have at4338 : ∀ {st3 : MachineState} {σ3 : RtState}, st3.pc = Host.addrOf (k + 4338) → Drop rt S σ T pool wp tb cell sc blocks ps m0 lines st.data [(224, 232)] (optB c4 p4 n4 ++ (optB c5 p5 n5 ++ (optB c6 p6 n6 ++ own'))) σ3 st3.data →
      reg st3.data .r12 = 1 → reg st3.data .r15 = fr m0 3136 → Reaches s0 st3 → Eventually (step1 Host.exe) R st3 := fun {st3 σ3} hpc3 h3 e12 e15 hr3 ↦ by
    obtain ⟨d1, d2, d3⟩ := ok_4338
    obtain ⟨d3, d4⟩ := two d3
    refine drop_opt hp hfree hSr H hAr h3 (i := 4338) (os := [208]) (vals := [p4]) f4338 hpc3 hr3 w4 rfl ⟨w4p, trivial⟩ (by decide) d1 d2 rfl fun st4 σ4 hpc4 h4 r4 _ hr4 ↦ ?_
    rw [ite_self] at hpc4
    have e12 := (r4 _ _ rfl (two d3).1 (two d4).1).trans e12
    have e15 := (r4 _ _ rfl (two d3).2 (two d4).2).trans e15
    -- From 4349 on.
    have at4349 : ∀ {st5 : MachineState} {σ5 : RtState}, st5.pc = Host.addrOf (k + 4349) → Drop rt S σ T pool wp tb cell sc blocks ps m0 lines st.data [(224, 232)] (optB c6 p6 n6 ++ own') σ5 st5.data →
        reg st5.data .r12 = 1 → reg st5.data .r15 = fr m0 3136 → Reaches s0 st5 → Eventually (step1 Host.exe) R st5 := fun {st5 σ5} hpc5 h5 e12 e15 hr5 ↦ by
      obtain ⟨d1, d2, d3, d5, d6⟩ := ok_4349
      obtain ⟨d3, d4⟩ := two d3
      have hcn : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hcap
      refine drop_opt hp hfree hSr H hAr h5 (i := 4349) (os := [264, 136, 144]) (vals := [p6, BitVec.ofNat 64 cap, vp]) f4349 hpc5 hr5 w6 rfl ⟨w6p, (show FrWord m0 136 (BitVec.ofNat 64 cap).toNat st.data by rw [hcn]; exact w7), w8, trivial⟩ (by decide) d1 d2 rfl fun st6 σ6 hpc6 h6 r6 f6 hr6 ↦ ?_
      rw [ite_self] at hpc6
      exact cont st6 σ6 hpc6 h6 ((r6 _ _ rfl (two d3).1 (two d4).1).trans e12) ((r6 _ _ rfl (two d3).2 (two d4).2).trans e15) ((congrArg BitVec.toNat (r6 _ _ rfl (two d5).1 (two d5).2)).trans hcn)
        (f6 224 _ (two d6).1 (two d6).2 (by decide)) hr6
    obtain ⟨d1, d2, d3⟩ := ok_4343
    obtain ⟨d3, d4⟩ := two d3
    refine drop_opt hp hfree hSr H hAr h4 (i := 4343) (os := [664]) (vals := [p5]) f4343 hpc4 hr4 w5 rfl ⟨w5p, trivial⟩ (by decide) d1 d2 rfl fun st5 σ5 hpc5 h5 r5 _ hr5 ↦ ?_
    have e12 := (r5 _ _ rfl (two d3).1 (two d4).1).trans e12
    have e15 := (r5 _ _ rfl (two d3).2 (two d4).2).trans e15
    by_cases h0 : c5 = 0
    · rw [ite_eq_left h0] at hpc5
      exact at4349 hpc5 h5 e12 e15 hr5
    · rw [ite_eq_right h0] at hpc5
      have hA := one_tB 4348 [] [152] 0
      have hg := g17 0 (reg st.data .r14)
      refine frame_walk H hAr h5.kept hS hp f4348 hA hg hpc5 (fun p hp' ↦ ?_) (fun w hw ↦ ?_) ⟨trivial, trivial⟩ hr5 ⟨fun st6 hl6 hr6 ↦ ?_, trivial⟩
      · obtain rfl := List.mem_singleton.mp hp'
        refine h5.kept.rsp.trans ((ptr_slot hA hg 0).trans ?_).symm
        simp [slot]
      · obtain rfl := List.mem_singleton.mp hw
        exact h5.frame.frWord w9 (by decide) (by decide)
      obtain ⟨u0, u1⟩ := two ok_4348
      obtain ⟨h6, -⟩ := h5.leaf H hAr hS hA hg hl6 u0 (by decide) (by decide) rfl h5.r14.symm
      exact at4349 hl6.2.2 h6 ((leaf_reg hl6 (rgv (two u1).1)).trans e12) ((leaf_reg hl6 (rgv (two u1).2)).trans e15) hr6
  have hbx2 := h2.rbx.trans hbx
  have hA := one_tB 4328 [(.rbx, .var 18)] [] 0
  have hg := g17 (reg st2.data .rbx) 0
  have at4333 : t ≠ 2 → ∀ {st3 : MachineState}, st3.pc = Host.addrOf (k + 4333) → Drop rt S σ T pool wp tb cell sc blocks ps m0 lines st.data [(224, 232)]
      (optB (if t = 2 then 0 else c3) p3 n3 ++ (optB c4 p4 n4 ++ (optB c5 p5 n5 ++ (optB c6 p6 n6 ++ own')))) σ2 st3.data →
      reg st3.data .r12 = 1 → reg st3.data .r15 = fr m0 3136 → Reaches s0 st3 → Eventually (step1 Host.exe) R st3 := fun h0 {st3} hpc3 h3 e12 e15 hr3 ↦ by
    rw [ite_eq_right h0] at h3
    obtain ⟨d1, d2, d3⟩ := ok_4333
    obtain ⟨d3, d4⟩ := two d3
    refine drop_opt hp hfree hSr H hAr h3 (i := 4333) (os := [808]) (vals := [p3]) f4333 hpc3 hr3 w3 rfl ⟨w3p, trivial⟩ (by decide) d1 d2 rfl fun st4 σ4 hpc4 h4 r4 _ hr4 ↦ ?_
    rw [ite_self] at hpc4
    exact at4338 hpc4 h4 ((r4 _ _ rfl (two d3).1 (two d4).1).trans e12) ((r4 _ _ rfl (two d3).2 (two d4).2).trans e15) hr4
  have ev : (p4328.envAt k (g1 (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (reg st2.data .rbx) 0) st2.data).vars 18 = BitVec.ofNat 64 t := hbx2
  have ht3 : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  obtain ⟨u0, u1⟩ := ok_4328
  obtain ⟨u0, v0⟩ := two u0
  obtain ⟨u1, v1⟩ := two u1
  refine frame_walk H hAr h2.kept hS hp f4328 hA hg hpc2 (fun p hp' ↦ ?_) (fun w hw ↦ absurd hw List.not_mem_nil) ⟨trivial, trivial, trivial, trivial⟩ hr2
    ⟨fun st3 hl3 hr3 ↦ ?_, fun st3 hl3 hr3 ↦ ?_, fun st3 hl3 hr3 ↦ ?_, trivial⟩
  · rcases List.mem_cons.mp hp' with rfl | hp'
    · refine h2.kept.rsp.trans ((ptr_slot hA hg 0).trans ?_).symm
      simp [slot]
    · obtain rfl := List.mem_singleton.mp hp'
      rfl
  · obtain ⟨h3, -⟩ := h2.leaf H hAr hS hA hg hl3 u0 (by decide) (by decide) rfl rfl
    refine at4333 (fun h0 ↦ ?_) hl3.2.2 h3 ((leaf_reg hl3 (rgv (two v0).1)).trans e12) ((leaf_reg hl3 (rgv (two v0).2)).trans e15) hr3
    have hc := hl3.2.1.1
    simp only [SBool.eval, Sym.eval] at hc
    rw [ev, h0] at hc
    exact absurd hc (by decide)
  · obtain ⟨h3, -⟩ := h2.leaf H hAr hS hA hg hl3 u1 (by decide) (by decide) rfl rfl
    have h0 : t = 2 := by
      have hc := hl3.2.1.1
      have hc' := hl3.2.1.2.1
      simp only [SBool.eval, Sym.eval] at hc hc'
      rw [ev] at hc hc'
      rcases ht3 with rfl | rfl | rfl
      · exact absurd hc' (by decide)
      · exact absurd hc (by decide)
      · rfl
    rw [ite_eq_left h0] at h3
    exact at4338 hl3.2.2 h3 ((leaf_reg hl3 (rgv (two v1).1)).trans e12) ((leaf_reg hl3 (rgv (two v1).2)).trans e15) hr3
  · obtain ⟨h3, -⟩ := h2.leaf H hAr hS hA hg hl3 u1 (by decide) (by decide) rfl rfl
    refine at4333 (fun h0 ↦ ?_) hl3.2.2 h3 ((leaf_reg hl3 (rgv (two v1).1)).trans e12) ((leaf_reg hl3 (rgv (two v1).2)).trans e15) hr3
    have hc := hl3.2.1.1
    simp only [SBool.eval, Sym.eval] at hc
    rw [ev, h0] at hc
    exact absurd hc (by decide)

end

#guard_axioms frees_lists
#guard_axioms frees_data
#guard_axioms frees_last

end ProverAsm.Whir.Rec.OpenFirst
