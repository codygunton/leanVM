module

public import ProverAsm.Layout.X64.Build.Wiring.HeadRun
public import ProverAsm.Layout.X64.Build.Wiring.Owners1
public import ProverAsm.Layout.X64.Build.Wiring.Owners2
public import ProverAsm.Layout.X64.Build.Wiring.Owners3
import ProverAsm.Heavy

/-!
# The bus's wiring in `cpu::prove_execution`: the owner lists (4352 to 4566)

`owners_run`: the code allocates the three owner lists, fills them from the one list, and frees that list. It ends at
4566, or at the stop of a failed allocation.
-/

namespace ProverAsm.Layout.X64.Wiring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Runtime.Fragment (fragBase)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

@[expose] public section

/-- A value that has the same meaning at two cuts with the same ghosts. -/
def plain : Sym → Bool
  | .lit _ | .var _ | .label _ | .ptr 0 _ => true
  | _ => false

/-- The ghosts at a loop's start: index 0, and the owner's region 16 bytes below the code's pointer. -/
def enterS (o : Nat) : List (Nat × Sym) :=
  [(40, .lit 0), (42, .bin .sub .W64 (.bin .add .W64 (.var o) (.lit 16)) (.lit 16))]

/-- The ghosts at the first loop's start. -/
def enter1 : List (Nat × Sym) := [(41, .var 36), (45, .lit (16 * nAll)), (46, endS)] ++ enterS 37

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {m0 : MachineData}
  {old new : List (BitVec 64 × Nat)} {txt rest : List (BitVec 64 × List UInt8)} {A B K l e : Cut2}
  {g : Nat → BitVec 64} {st : MachineState} {all : List UInt8} {S1 S2 S3 : SState} {E n j : Nat} {dead : SBool}

/-- **The one list as a region**, at the same state. -/
theorem Atc.withList (h0 : StartOk rt S σ0 m0) (hrod : RodOk m0) (hS : 8 ≤ S) (hA : Atc k m0 A g st)
    (hs : Shape A []) (hs' : Shape B rsA) (hro : ∀ r, 1 ≤ r → r < 8 → r ∈ B.ro) (hi : B.i = A.i)
    (hR : Run rt S σ0 m0 old new txt σ st.data) (hL : (g 36, 16 * nAll) ∈ new) (hbd : B.bounds = [])
    (hw : ∀ w ∈ B.words, w ∈ A.words ∧ w.r < 8 ∧ plain w.v = true)
    (hr : ∀ p ∈ B.regs, (A.S.reg p.1 = some p.2 ∧ plain p.2 = true) ∨
      st.data.regs.get64 p.1 = p.2.eval (B.envAt k g st.data)) : Atc k m0 B g st := by
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (k + B.i) := by rw [hi]; exact hA.pc
  subst hpc
  have hl := hA.low hs
  have base : ∀ r < 8, (B.envAt k g d).base r = (A.envAt k g d).base r := fun r h8 => by
    show (((B.regions g)[r]?).map _).getD _ = (((A.regions g)[r]?).map _).getD _
    rw [region_get hs' hl h8, region_get hs hl h8]
  have ev : ∀ s : Sym, plain s = true → s.eval (B.envAt k g d) = s.eval (A.envAt k g d) := fun s h => by
    unfold plain at h
    split at h
    · rfl
    · rfl
    · rfl
    · exact congrArg (· + _) (base 0 (by decide))
    · cases h
  refine atc_build h0 hrod hS hR hs' hro hl (fun x hx => ?_) (fun a c x y hne hx hy => ?_) (fun p hp => ?_)
    (fun w hw' => .inr fun i hi' => ?_) fun q hq => (by rw [hbd] at hq; cases hq)
  · obtain rfl := List.mem_singleton.mp hx
    exact (good_part hR.heap.rtAt (hR.heap.mem_live hL) (BitVec.add_zero _).symm (by dsimp only; omega)
      (by decide)).1
  · match a, c, hx, hy with
    | 0, 0, _, _ => exact absurd rfl hne
    | _ + 1, _, hx, _ => cases hx
    | 0, _ + 1, _, hy => cases hy
  · rcases hr p hp with ⟨h1, h2⟩ | h
    · rw [ev _ h2]
      exact hA.m.regs _ _ h1
    · exact h
  · obtain ⟨h1, h2, h3⟩ := hw w hw'
    rw [base _ h2, ev _ h3]
    exact hA.m.known w h1 i hi'

/-- The test of an allocation's result. -/
def someS (j : Nat) : SBool := .not (.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0))

/-- **One owner list**, from the return of its allocation (`K`) to the end of its loop (`e`). -/
theorem side_run (hp : Placed code k) (h0 : StartOk rt S σ0 m0) (hS : 8 ≤ S) (hK : Shape K []) (hl : Shape l rsL)
    (he : Shape e []) (hlb : l.bounds = []) (heb : e.bounds = []) {src : List Nat} (hn : src.length = n)
    (hw : run code jt cuts K.i K.S = some [⟨[(someS j, true)], S1, .at l.i⟩, ⟨[(someS j, false)], S2, .at 4509⟩])
    {σs : List (Nat × Sym)} (ok1 : edgeOk2 σs K l 8 S1 limF = true) (hσ : σs.all (fun q => decide (40 ≤ q.1)) = true)
    (ok2 : edgeOk2 [] K (stopC 4509) 8 S2 limF = true)
    (hstop : run code jt cuts 4509 (stopC 4509).S = some [⟨[], S3, .call rawVecHandleErrorLabel 4510⟩])
    (hdi : S3.reg .rdi = some (.lit 8)) (hW : ∀ v < 8, TurnOk l e n dead v) (hE : E + n ≤ 167) (hn0 : 0 < n)
    (hv : ∀ v ∈ src, v < 8) (hA : Atc k m0 K g st)
    (hq : (g j = 0 ∧ Run rt S σ0 m0 old new rest σ st.data) ∨ (g j ≠ 0 ∧ (g j, 24 * n) ∉ new ∧
      Run rt S σ0 m0 old ((g j, 24 * n) :: new) rest σ st.data))
    (hT : Turn E (g j) g 0 (gOf σs (K.envAt k g st.data)))
    (hdead : ∀ i < n, ∀ g', Turn E (g j) g i g' → ∀ v d, dead.eval ((srcC l v).envAt k g' d) = false)
    (hL : (g 36, 16 * nAll) ∈ new) (hall : (g 36, all) ∈ rest) (hrest : ∀ t ∈ rest, ∃ b ∈ new, TxtIn t b)
    (hsrc : ∀ i (h : i < src.length), HasWord all (16 * (E + i)) src[i]) :
    Eventually (step1 Host.exe) (fun st' => AllocStop st' ∨ ∃ g' bs, Atc k m0 e g' st' ∧
      Turn E (g j) g n g' ∧ Owners bs (src.map ownOf) ∧ g j ≠ 0 ∧ (g j, 24 * n) ∉ new ∧
      Run rt S σ0 m0 old ((g j, 24 * n) :: new) ((g j, bs) :: rest) σ st'.data) st := by
  subst hn
  have hc : (someS j).eval (K.envAt k g st.data) = !decide (g j = 0) := by
    show (!SBool.eval _ _) = _
    rw [test_eval]
    rfl
  refine hA.walk hp hw ⟨trivial, trivial, trivial⟩ ⟨fun st1 ⟨hm, hc1, hpc⟩ => ?_, fun st1 ⟨hm, hc1, hpc⟩ => ?_, trivial⟩
  · have hc1 := hc1.1
    dsimp only at hc1
    rw [hc] at hc1
    rcases hq with ⟨hz, -⟩ | ⟨hne, hnn, hR⟩
    · rw [hz] at hc1
      exact absurd hc1 (by decide)
    have hw1 : writesWithin S1 limF = true := by
      simp only [edgeOk2, Bool.and_eq_true] at ok1
      exact ok1.1.1.2
    have hR1 := hR.leafF h0 hS hA (by rw [hK.rs]; rfl) hm hw1
    have g36 : ∀ {m}, m < 40 → gOf σs (K.envAt k g st.data) m = g m := fun h => gOf_low hσ _ h
    have hσ30 : σs.all (fun q => decide (30 ≤ q.1)) = true := by
      rw [List.all_eq_true] at hσ ⊢
      intro x hx
      have := hσ x hx
      simp only [decide_eq_true_eq] at this ⊢
      omega
    have hO : (g j, 24 * src.length) ∈ (g j, 24 * src.length) :: new := List.mem_cons_self
    have hL' := List.mem_cons_of_mem (g j, 24 * src.length) hL
    have hLO : (g 36, 16 * nAll) ≠ (g j, 24 * src.length) := fun h => hnn (h ▸ hL)
    obtain ⟨G1, -, in1⟩ := good_part hR1.heap.rtAt (hR1.heap.mem_live hL') hT.entry (n := 16)
      (by show _ ≤ 16 * 167; omega) (by decide)
    obtain ⟨G2, -, in2⟩ := good_part hR1.heap.rtAt (hR1.heap.mem_live hO) hT.owner (n := 24)
      (by dsimp only; omega) (by decide)
    have hap := apart_of_off G1.noWrap G2.noWrap G1.pos G2.pos fun q h1 h2 =>
      hR1.heap.off_block (hR1.heap.mem_live hL') (hR1.heap.mem_live hO) hLO (in1 q h1) (in2 q h2)
    have hB : Atc k m0 l (gOf σs (K.envAt k g st.data)) st1 := hA.jump h0 hS hK hl hm hpc hR1 ok1 hσ30
      (fun x hx => by
        simp only [rsL, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact G1
        · exact G2)
      (fun a c x y hne hx hy => by
        match a, c, hx, hy with
        | 0, 0, _, _ => exact absurd rfl hne
        | 0, 1, hx, hy => cases hx; cases hy; exact hap
        | 1, 0, hx, hy => cases hx; cases hy; exact Or.symm hap
        | 1, 1, _, _ => exact absurd rfl hne
        | _ + 2, _, hx, _ => cases hx
        | 0, _ + 2, _, hy => cases hy
        | 1, _ + 2, _, hy => cases hy) (fun q hq => (by rw [hlb] at hq; cases hq))
    have hR2 : Run rt S σ0 m0 old ((g j, 24 * src.length) :: new) ((g j, []) :: rest) σ st1.data :=
      hR1.retxt h0 fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨⟨_, List.mem_cons_self, TxtIn.self _ _ (Nat.zero_le _)⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩
        · exact hR1.heap.txt t ht
    have hr : Around ((g j, 24 * src.length) :: new) rest (g 36) (g j) src.length all :=
      ⟨hL', hO, hLO, hall, fun t ht => by
        obtain ⟨b, hb, hin⟩ := hrest t ht
        exact ⟨b, List.mem_cons_of_mem _ hb, fun h => hnn (h ▸ hb), hin⟩⟩
    exact (loop_run hp h0 hS hl he hlb heb hW hE hv hdead hr hsrc (src.length - 1) 0 (by omega) st1 _ [] hB hT
      Owners.nil hR2).mono fun st2 ⟨g', bs, h1, h2, h3, h4⟩ => .inr ⟨g', bs, h1, h2, h3, hne, hnn, h4⟩
  · have hc1 := hc1.1
    dsimp only at hc1
    rw [hc] at hc1
    rcases hq with ⟨-, hR⟩ | ⟨hne, -⟩
    · have hw2 : writesWithin S2 limF = true := by
        simp only [edgeOk2, Bool.and_eq_true] at ok2
        exact ok2.1.1.2
      exact (stop_run (rs := []) hp h0 hS hA hK hm hpc (hR.leafF h0 hS hA (by rw [hK.rs]; rfl) hm hw2) ok2 hstop
        hdi).mono fun _ h => .inl h
    · exact absurd hc1 (by simp [hne])

/-- The entries of a part of the one list. -/
theorem part_word {l1 l2 l3 : List Nat} (h : Entries all (l1 ++ l2 ++ l3)) (hn : l1.length = n) (i : Nat)
    (hi : i < l2.length) : HasWord all (16 * (n + i)) l2[i] := by
  subst hn
  have := h.2 (l1.length + i) (by simp only [List.length_append]; omega)
  rwa [List.getElem_append_left (by simp only [List.length_append]; omega),
    List.getElem_append_right (Nat.le_add_right _ _), List.getElem_of_eq rfl,
    show ∀ h, l2[l1.length + i - l1.length]'h = l2[i] from fun h => by congr 1; omega] at this

/-- What the three owner lists are: their blocks and their strings. -/
structure OwnBlocks (g : Nat → BitVec 64) (b1 b2 b3 : List UInt8) : Prop where
  push : Owners b1 (srcPush.map ownOf)
  pull : Owners b2 (srcPull.map ownOf)
  count : Owners b3 (srcCount.map ownOf)
  ne1 : g 37 ≠ 0
  ne2 : g 38 ≠ 0
  ne3 : g 39 ≠ 0
  ne12 : g 37 ≠ g 38

/-- The blocks of the owner lists. -/
def ownNew (g : Nat → BitVec 64) : List (BitVec 64 × Nat) :=
  [(g 39, 24 * nCount), (g 38, 24 * nPull), (g 37, 24 * nPush)]

/-- Their strings. -/
def ownTxt (g : Nat → BitVec 64) (b1 b2 b3 : List UInt8) : List (BitVec 64 × List UInt8) :=
  [(g 39, b3), (g 38, b2), (g 37, b1)]

/-- The ghosts that a loop's turns keep, after a call with the result `j`. -/
theorem after_low {σs : List (Nat × Sym)} (hσ : σs.all (fun q => decide (40 ≤ q.1)) = true) {d : MachineData}
    {g' : Nat → BitVec 64} (hg : ∀ i, i ≠ j → g' i = gOf σs (A.envAt k g d) i) {i : Nat} (hi : i < 40) (hj : i ≠ j) :
    g' i = g i := (hg i hj).trans (gOf_low hσ i hi)

/-- **4352 to 4566.** -/
theorem owners_run (hp : Placed code k) (h0 : StartOk rt S σ0 m0) (hrod : RodOk m0) (hS : Sr + 8 ≤ S)
    (hal : RustAllocSpec rt Sr) (hfree : FreeSpec rt Sr) (hA : Atc k m0 k7 g st) (hE : Entries all srcAll)
    (hR : Run rt S σ0 m0 old [(g 36, 16 * nAll)] [(g 36, all)] σ st.data) :
    Eventually (step1 Host.exe) (fun st' => AllocStop st' ∨ ∃ g' b1 b2 b3, Atc k m0 k14 g' st' ∧
      OwnBlocks g' b1 b2 b3 ∧ ∃ σ', Run rt S σ0 m0 old (ownNew g') (ownTxt g' b1 b2 b3) σ' st'.data) st := by
  have hS8 : 8 ≤ S := by omega
  have eA : (g 36, 16 * nAll) ∈ [(g 36, 16 * nAll)] := List.mem_cons_self
  have hwrd1 := part_word (l1 := []) (l2 := srcPush) (l3 := srcPull ++ srcCount) (n := 0) (by
    rw [List.nil_append, ← List.append_assoc]; exact hE) rfl
  have hwrd2 := part_word (l1 := srcPush) (l2 := srcPull) (l3 := srcCount) hE src_len.1
  have hwrd3 := part_word (l1 := srcPush ++ srcPull) (l2 := srcCount) (l3 := []) (n := 118) (by
    rw [List.append_nil]; exact hE) (by rw [List.length_append, src_len.1, src_len.2.1])
  have low1 : ∀ v ∈ srcPush, v < 8 := fun v hv => src_lt v (by simp [hv])
  have low2 : ∀ v ∈ srcPull, v < 8 := fun v hv => src_lt v (by simp [hv])
  have low3 : ∀ v ∈ srcCount, v < 8 := fun v hv => src_lt v (by simp [hv])
  -- the push side
  refine hA.walk hp w7 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine (rust_alloc_call (j := 37) (n := 24 * nPush) (B := k8) (σs := []) (rs := [])
    ⟨hA, rfl, rfl, hm, hpc, rfl, by decide +kernel, rfl, rfl⟩ (fun _ h => absurd h List.not_mem_nil) h0 hS hal hR rfl
    rfl (by decide) (by decide)).bind fun st2 ⟨g2, hA2, hg2, σ2, hq2⟩ => ?_
  have k2 : ∀ {i}, i < 40 → i ≠ 37 → g2 i = g i := fun h h' => after_low (by decide) hg2 h h'
  have hq2' : (g2 37 = 0 ∧ Run rt S σ0 m0 old [(g 36, 16 * nAll)] [(g 36, all)] σ2 st2.data) ∨ (g2 37 ≠ 0 ∧
      (g2 37, 24 * nPush) ∉ [(g 36, 16 * nAll)] ∧
      Run rt S σ0 m0 old ((g2 37, 24 * nPush) :: [(g 36, 16 * nAll)]) [(g 36, all)] σ2 st2.data) :=
    hq2.imp id fun ⟨h1, _, h2, h3⟩ => ⟨h1, h2, h3⟩
  rw [← k2 (i := 36) (by decide) (by decide)] at hq2'
  refine (side_run (K := k8) (l := l1) (e := e1) (j := 37) (E := 0) (σs := enter1) hp h0 hS8
    ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl src_len.1 w8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s4509 rfl turns1 (by decide) (by decide) low1 hA2 hq2'
    ⟨fun i hi => gOf_low (N := 40) (by decide +kernel) i hi, rfl, (BitVec.add_zero _).symm, ?_, ?_, fun _ => rfl⟩
    (fun i hi g' hT v d => dead1_no hT (Nat.lt_trans hi (by decide))) List.mem_cons_self List.mem_cons_self
    (fun t ht => ⟨_, List.mem_cons_self, ?_⟩) hwrd1).bind fun st3 h3 => ?_
  · show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g2 37) (BitVec.ofNat 64 16)) (BitVec.ofNat 64 16) = _
    rw [add64, sub64, BitVec.add_sub_cancel]
    exact (BitVec.add_zero _).symm
  · exact add64 _ _
  · obtain rfl := List.mem_singleton.mp ht
    exact TxtIn.self _ _ (by rw [hE.1]; decide +kernel)
  rcases h3 with h3 | ⟨g3, b1, hA3, hT3, hO1, ne1, nn1, hR3⟩
  · exact .done _ (.inl h3)
  have g3k : ∀ {i}, i < 40 → g3 i = g2 i := fun h => hT3.keep _ h
  rw [← g3k (i := 36) (by decide), ← g3k (i := 37) (by decide)] at hR3
  -- the pull side
  have hA3' : Atc k m0 k9 g3 st3 := hA3.withList h0 hrod hS8 ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
    (by decide) rfl hR3 (by simp) rfl (by decide +kernel) (fun p hp => by
      simp only [k9, cut, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inl (by decide +kernel)
      · exact .inl (by decide +kernel)
      · exact .inl (by decide +kernel)
      · exact .inl (by decide +kernel)
      · exact .inr ((hA3.m.regs .r13 (.var 46) (by decide +kernel)).trans
          (hT3.last.trans (by rw [← g3k (i := 36) (by decide)]; rfl)))
      · exact .inr ((hA3.m.regs .r14 (.var 41) (by decide +kernel)).trans
          (hT3.entry.trans (by rw [← g3k (i := 36) (by decide)]; rfl)))
      · exact .inl (by decide +kernel))
  refine hA3'.walk hp w9 ⟨rfl, trivial⟩ ⟨fun st4 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine (rust_alloc_call (j := 38) (n := 24 * nPull) (B := k10) (σs := endG nPush) (rs := rsA)
    ⟨hA3', rfl, rfl, hm, hpc, rfl, by decide +kernel, rfl, rfl⟩ (fun x hx => by
      obtain rfl := List.mem_singleton.mp hx
      simp) h0 hS hal hR3 rfl rfl (by decide) (by decide)).bind fun st5 ⟨g5, hA5, hg5, σ5, hq5⟩ => ?_
  have k5' : ∀ {i}, i < 40 → i ≠ 38 → g5 i = g3 i := fun h h' => after_low (by decide) hg5 h h'
  have hq5' := hq5.imp id fun (⟨h1, _, h2, h3⟩ : _ ∧ _ ∧ _ ∧ _) => (⟨h1, h2, h3⟩ : _ ∧ _ ∧ _)
  rw [← k5' (i := 36) (by decide) (by decide), ← k5' (i := 37) (by decide) (by decide)] at hq5'
  refine (side_run (K := k10) (l := l2) (e := e2) (j := 38) (E := 59) (σs := enterS 38) hp h0 hS8
    ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl src_len.2.1 w10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s4509 rfl turns2 (by decide) (by decide) low2 hA5 hq5'
    ⟨fun i hi => gOf_low (N := 40) (by decide +kernel) i hi, rfl, ?_, ?_, ?_, fun h => absurd h (by decide)⟩
    (fun i hi g' hT v d => dead2_no ⟨rfl, rfl, rfl, rfl, rfl⟩ hT (Nat.add_lt_add_left hi 59 |>.trans (by decide)))
    (by simp) (by simp) (fun t ht => ?_) hwrd2).bind fun st6 h6 => ?_
  · refine (hg5 41 (by decide)).trans ?_
    rw [k5' (i := 36) (by decide) (by decide)]
    rfl
  · show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g5 38) (BitVec.ofNat 64 16)) (BitVec.ofNat 64 16) = _
    rw [add64, sub64, BitVec.add_sub_cancel]
    exact (BitVec.add_zero _).symm
  · refine (hg5 46 (by decide)).trans ?_
    rw [k5' (i := 36) (by decide) (by decide)]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨(g5 37, 24 * nPush), by simp, TxtIn.self _ _ (by rw [hO1.1]; decide +kernel)⟩
    · exact ⟨(g5 36, 16 * nAll), by simp, TxtIn.self _ _ (by rw [hE.1]; decide +kernel)⟩
  rcases h6 with h6 | ⟨g6, b2, hA6, hT6, hO2, ne2, nn2, hR6⟩
  · exact .done _ (.inl h6)
  have g6k : ∀ {i}, i < 40 → g6 i = g5 i := fun h => hT6.keep _ h
  rw [← g6k (i := 36) (by decide), ← g6k (i := 37) (by decide), ← g6k (i := 38) (by decide)] at hR6
  -- the count side
  have hA6' : Atc k m0 k11 g6 st6 := hA6.withList h0 hrod hS8 ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
    (by decide) rfl hR6 (by simp) rfl (by decide +kernel) (fun p hp => by
      simp only [k11, cut, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inl (by decide +kernel)
      · exact .inl (by decide +kernel)
      · exact .inl (by decide +kernel)
      · exact .inl (by decide +kernel)
      · exact .inr ((hA6.m.regs .r13 (.var 46) (by decide +kernel)).trans
          (hT6.last.trans (by rw [← g6k (i := 36) (by decide)]; rfl)))
      · exact .inr ((hA6.m.regs .r14 (.var 41) (by decide +kernel)).trans
          (hT6.entry.trans (by rw [← g6k (i := 36) (by decide)]; rfl)))
      · exact .inl (by decide +kernel))
  refine hA6'.walk hp w11 ⟨rfl, trivial⟩ ⟨fun st7 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine (rust_alloc_call (j := 39) (n := 24 * nCount) (B := k12) (σs := endG (nPush + nPull)) (rs := rsA)
    ⟨hA6', rfl, rfl, hm, hpc, rfl, by decide +kernel, rfl, rfl⟩ (fun x hx => by
      obtain rfl := List.mem_singleton.mp hx
      simp) h0 hS hal hR6 rfl rfl (by decide) (by decide)).bind fun st8 ⟨g8, hA8, hg8, σ8, hq8⟩ => ?_
  have k8' : ∀ {i}, i < 40 → i ≠ 39 → g8 i = g6 i := fun h h' => after_low (by decide) hg8 h h'
  have hq8' := hq8.imp id fun (⟨h1, _, h2, h3⟩ : _ ∧ _ ∧ _ ∧ _) => (⟨h1, h2, h3⟩ : _ ∧ _ ∧ _)
  rw [← k8' (i := 36) (by decide) (by decide), ← k8' (i := 37) (by decide) (by decide),
    ← k8' (i := 38) (by decide) (by decide)] at hq8'
  refine (side_run (K := k12) (l := l3) (e := k13) (j := 39) (E := 118) (σs := enterS 39) hp h0 hS8
    ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl src_len.2.2 w12
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s4509 rfl turns3 (by decide) (by decide) low3 hA8 hq8'
    ⟨fun i hi => gOf_low (N := 40) (by decide +kernel) i hi, rfl, ?_, ?_, ?_, fun h => absurd h (by decide)⟩
    (fun i hi g' hT v d => dead2_no ⟨rfl, rfl, rfl, rfl, rfl⟩ hT (Nat.add_lt_add_left hi 118 |>.trans_le (by decide)))
    (by simp) (by simp) (fun t ht => ?_) hwrd3).bind fun st9 h9 => ?_
  · refine (hg8 41 (by decide)).trans ?_
    rw [k8' (i := 36) (by decide) (by decide)]
    rfl
  · show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g8 39) (BitVec.ofNat 64 16)) (BitVec.ofNat 64 16) = _
    rw [add64, sub64, BitVec.add_sub_cancel]
    exact (BitVec.add_zero _).symm
  · refine (hg8 46 (by decide)).trans ?_
    rw [k8' (i := 36) (by decide) (by decide)]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨(g8 38, 24 * nPull), by simp, TxtIn.self _ _ (by rw [hO2.1]; decide +kernel)⟩
    · exact ⟨(g8 37, 24 * nPush), by simp, TxtIn.self _ _ (by rw [hO1.1]; decide +kernel)⟩
    · exact ⟨(g8 36, 16 * nAll), by simp, TxtIn.self _ _ (by rw [hE.1]; decide +kernel)⟩
  rcases h9 with h9 | ⟨g9, b3, hA9, hT9, hO3, ne3, nn3, hR9⟩
  · exact .done _ (.inl h9)
  have g9k : ∀ {i}, i < 40 → g9 i = g8 i := fun h => hT9.keep _ h
  rw [← g9k (i := 36) (by decide), ← g9k (i := 37) (by decide), ← g9k (i := 38) (by decide),
    ← g9k (i := 39) (by decide)] at hR9
  -- the one list goes
  have h37 : g9 37 = g2 37 := by
    rw [g9k (by decide), k8' (by decide) (by decide), g6k (by decide), k5' (by decide) (by decide), g3k (by decide)]
  have h38 : g9 38 = g5 38 := by
    rw [g9k (by decide), k8' (by decide) (by decide), g6k (by decide)]
  have h12 : g9 37 ≠ g9 38 := fun h => nn2 (by
    rw [← h38, ← h, show g5 37 = g9 37 by
      rw [h37, k5' (by decide) (by decide), g3k (by decide)]]
    simp)
  refine hA9.walk hp w13 ⟨rfl, trivial⟩ ⟨fun st10 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine (free_new (b := (g9 36, 16 * nAll)) (B := k14) (new' := ownNew g9) (txt' := ownTxt g9 b1 b2 b3)
    ⟨hA9, rfl, rfl, hm, hpc, rfl, by decide +kernel, rfl, rfl⟩ h0 hS hfree hR9 rfl rfl (by simp) (fun x => ?_)
    fun t ht => ?_).mono fun st11 ⟨hA11, σ11, hR11⟩ => .inr ⟨g9, b1, b2, b3, hA11, ⟨hO1, hO2, hO3, by
      rw [h37]; exact ne1, by rw [h38]; exact ne2, by rw [g9k (by decide)]; exact ne3, h12⟩, σ11, hR11⟩
  · have hd : ∀ (p : BitVec 64) (n : Nat), n ≠ 16 * nAll → (p, n) ≠ (g9 36, 16 * nAll) := fun p n h h' =>
      h (Prod.mk.inj h').2
    simp only [ownNew, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨.inl rfl, hd _ _ (by decide)⟩
      · exact ⟨.inr (.inl rfl), hd _ _ (by decide)⟩
      · exact ⟨.inr (.inr (.inl rfl)), hd _ _ (by decide)⟩
    · rintro ⟨rfl | rfl | rfl | rfl, h⟩
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
      · exact absurd rfl h
  · simp only [ownTxt, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by simp, (g9 39, 24 * nCount), by simp [ownNew], TxtIn.self _ _ (by rw [hO3.1]; decide +kernel)⟩
    · exact ⟨by simp, (g9 38, 24 * nPull), by simp [ownNew], TxtIn.self _ _ (by rw [hO2.1]; decide +kernel)⟩
    · exact ⟨by simp, (g9 37, 24 * nPush), by simp [ownNew], TxtIn.self _ _ (by rw [hO1.1]; decide +kernel)⟩

end

end

#guard_axioms owners_run

end ProverAsm.Layout.X64.Wiring
