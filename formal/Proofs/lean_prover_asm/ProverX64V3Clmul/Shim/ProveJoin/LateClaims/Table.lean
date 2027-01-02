module

public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.Draws
import ProverAsm.Bus.X64.TableInputs.Powers
import NativeProver.Transcript.Bytes
import ProverAsm.Transcript.X64Tier.Draw
import ProverAsm.Bus.X64.Balance.Decompose.Need
import ProverAsm.Mle.Eq
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The draws from their start to the table of the seven

`draws`: 5423 to 5585, with one other end, a refused allocation: of the block of the seven challenges or inside `eq_table`.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement hiding WordAt
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Bus.X64.BodyKit (KeptAt Home Seen OwnSame own_seen got_seen own_live got_own own_nodup own_eq own_apart frOf inRange_lt' RoAt clear)
open ProverAsm.Statement.TranscriptTier (duplexStack DuplexSpec rcSize RcAt duplexed duplexSym FsAt)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile

set_option linter.unusedSectionVars false
set_option Elab.async false

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k i : Nat} {s0 st : MachineState} {R : MachineState → Prop} {d0 : DataMem} {p q : BitVec 64} {sp : Sponge}

variable (H : Home rt S σ T pool wp tb cell sc blocks [] W m0) (hpl : Placed peCode k) (U : DrawUse rt S Sr σ T pool wp tb cell sc blocks m0)
include H hpl U

/-- The draws of the seven from the number `i` on. -/
theorem seven_all (hg : sp.ground = none) (cont : ∀ st', Seven rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 d0 own p q sp σ' 6 st' → Eventually (step1 Host.exe) R st') :
    ∀ n i {st : MachineState}, i + n = 6 → Seven rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 d0 own p q sp σ' i st → Eventually (step1 Host.exe) R st
  | 0, i, st, hi, h => by
    obtain rfl : i = 6 := hi
    exact cont st h
  | n + 1, i, st, hi, h => seven_next H hpl U hg h (by omega) fun st' h' ↦ seven_all hg cont n (i + 1) (by omega) h'

/-- **The table of the seven challenges**, from the last draw: their block is freed. -/
theorem seven_table (h : Seven rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 d0 own p q sp σ' 6 st) (stop : ∀ st', Refused k s0 st' → R st')
    (cont : ∀ st' σ'' lines'' buf, Here rt S σ T pool wp tb cell sc blocks W m0 lines'' k s0 drawL d0 5585 ((buf, 3072) :: own) own σ'' st' → reg st'.data .rbx = q → BytesAt st'.data.dmem (fr m0 928) (drawAt sp 0).toBytes →
      WordAt st'.data.dmem (fr m0 1344) 8 128 → WordAt st'.data.dmem (fr m0 1352) 8 buf.toNat → WordAt st'.data.dmem (fr m0 1360) 8 128 → EsAt st'.data.dmem buf (LeanVM.Prover.eqTable (sevenAt sp)).toList →
      FsAt st'.data.dmem (fr m0 960) (drawn sp 8) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hm : (p, 168) ∈ (p, 168) :: own := List.mem_cons_self
  have hroom := U.room
  have hlen : (sevenAt sp).length = 7 := by simp [sevenAt]
  obtain ⟨u, hu⟩ := limbs_at h.now
  have hu' : ∀ j < 3, WordAt st.data.dmem (fr m0 (480 + 8 * j)) 8 (u j).toNat := fun j hj ↦ by rw [fr_add]; exact hu j hj
  have g3 : ∀ j < 3, ghosts m0 [p, q, u 0, u 1, u 2] (20 + j) = u j := fun j hj ↦ by interval_cases j <;> rfl
  refine go H hpl h.here.kept okTable [p, q, u 0, u 1, u 2] 168 rfl rfl h.here.pc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact own_seen H h.here.kept hm) (List.pairwise_singleton _ _)
    (.inr ⟨(p, 168), rfl, le_rfl, fun q hq ↦ ⟨(p, 168), hm, hq⟩⟩) h.here.reach ⟨reg_base h.r15 rfl, h.rbx, trivial⟩ (fws_in 3 480 20 fun j hj ↦ ?_) rfl trivial trivial trivial ⟨rfl, trivial⟩ rfl
    ⟨fun st' G K ↦ ?_, trivial⟩
  · show WordAt _ _ 8 (ghosts m0 _ (20 + j)).toNat
    rw [g3 j hj]
    exact hu' j hj
  obtain ⟨w0, w1, w2, -⟩ := G.words
  obtain ⟨r1, r2, r3, r4, r5, -⟩ := G.regs
  have hb : BytesAt st'.data.dmem (p + BitVec.ofNat 64 (24 * 6)) (drawAt sp (6 + 1)).toBytes := bytes_move h.now hu fun j hj ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    interval_cases j
    · exact w0
    · exact w1
    · exact w2
  obtain ⟨o1, o2⟩ := stored H hpl U h (by omega) G (fun r hr h1 ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact absurd h1 (by decide)
    · rfl) hb
  have hf : FrSame m0 [] st.data.dmem st'.data.dmem := FrSame.mono G.frame rfl
  have hsi : reg st'.data .rsi = p := r4.trans (ptr0_eval _ _)
  have hE : EsAt st'.data.dmem (reg st'.data .rsi) (sevenAt sp) := by
    rw [hsi]
    have hw : NoWrap p (24 * (sevenAt sp).length) := by rw [hlen]; exact (own_live K hm).2.1
    refine ProverAsm.Bus.X64.TableInputs.esAt_of_elems hw fun j hj ↦ ?_
    have hj' : j < 7 := hlen ▸ hj
    simp only [sevenAt, List.getElem_map, List.getElem_range]
    have hw7 : p.toNat + 168 ≤ 2 ^ 64 := (own_live K hm).2.1
    exact ⟨by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega), List.length_singleton]; omega, by simpa using o2 j (by omega)⟩
  refine eq_table_step H U.eq U.eqTable U.low (by unfold eqStack; omega) K G.pc.1 (r3.trans (frame_ptr H (rs := [(p, 168)]) rfl 1344)) (by omega) (r5.trans (by rw [hlen]; rfl)) (by omega) hE
    (fun _ ↦ ⟨hm, fun q hq ↦ by rw [hsi, hlen] at hq; exact hq⟩) G.reach (fun s2 hr2 ha ↦ stop s2 (refused_sub eqTable_sub G.reach G.pc.1 hr2 ha)) fun s2 σ2 l2 buf K2 A z0 z1 z2 hT h0 h8 ↦ ?_
  rw [hlen] at K2 z0 z2
  have hg2 := frSame_add (L := drawL) (frSame_add h.here.frame hf rfl) A.frame rfl
  have r1' : reg st'.data .r15 = p := r1.trans (ptr0_eval _ _)
  have b15 : reg s2.data .r15 = p := (A.regs .r15 rfl).trans r1'
  have bbx : reg s2.data .rbx = q := (A.regs .rbx rfl).trans r2
  have first2 := scalar_keep (scalar_keep h.first hf rfl (by omega)) A.frame rfl (by omega)
  have hfs : ∀ {d d' : DataMem} {L : List (Nat × Nat)}, FsAt d (fr m0 960) (drawn sp 8) → FrSame m0 L d d' → clear L 960 240 = true → FsAt d' (fr m0 960) (drawn sp 8) := fun {d d' L} ⟨B, hB, hat⟩ hs hc ↦
    ⟨B, hB, fun i hi ↦ (hs.byte hc (by omega) (by rwa [ProverAsm.Transcript.X64Tier.stateBytes_length hB] at hi)).trans (hat i hi)⟩
  have fs2 := hfs (hfs h.sponge hf rfl) A.frame rfl
  -- the block of the seven is the first of the held ones
  have hnd := own_nodup K2
  have K3 : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ2 l2 ((p, 168) :: (buf, 3072) :: own) s2.data := K2.perm (List.Perm.swap _ _ _)
  have h3 : Here rt S σ T pool wp tb cell sc blocks W m0 l2 k s0 drawL d0 5583 ((p, 168) :: (buf, 3072) :: own) own σ2 s2 :=
    ⟨A.pc.trans G.pc.2, K3, hg2, o1.trans (A.blocks.sub fun c hc ↦ List.mem_cons_of_mem _ hc), A.reach⟩
  obtain ⟨hs, ha⟩ := got_only H K3 free_sym
  refine go H hpl K3 okFreeD [p, q, gotAddr "free"] 0 rfl rfl h3.pc hs ha (.inl rfl) h3.reach ⟨b15, bbx, trivial⟩ ⟨got_word K3 free_sym, trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨rfl, trivial⟩ rfl ⟨fun s3 G3 K3' ↦ ?_, trivial⟩
  have f3 : FrSame m0 [] s2.data.dmem s3.data.dmem := FrSame.mono G3.frame rfl
  have hbuf : (buf, 3072) ∈ (p, 168) :: (buf, 3072) :: own := List.mem_cons_of_mem _ List.mem_cons_self
  have h3b := h3.rebase
  refine Here.free H U.free (by omega) (kp' := (buf, 3072) :: own) ⟨h3.pc, h3.kept, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, h3.reach⟩ (L := []) (d0 := s2.data.dmem) (kp := (p, 168) :: (buf, 3072) :: own) (fun _ h ↦ h) (fun c hc ↦ ⟨hc, List.mem_cons_of_mem _ hc⟩)
    G3 K3' rfl rfl G3.regs.1 fun s4 σ4 h4 rr ww ↦ ?_
  have wd : ∀ {o v : Nat}, o + 8 ≤ 2888 → WordAt s2.data.dmem (fr m0 o) 8 v → WordAt s4.data.dmem (fr m0 o) 8 v := fun ho hw ↦ h4.frame.word rfl ho hw
  refine cont s4 σ4 l2 buf ⟨h4.pc, h4.kept, frSame_add h3.frame h4.frame rfl, h3.same.trans (h4.same.sub fun c hc ↦ List.mem_cons_of_mem _ hc), h4.reach⟩ ((rr .rbx rfl).trans G3.regs.2.1) (scalar_keep first2 h4.frame rfl (by omega))
    (wd (by omega) z0) (wd (by omega) z1) (wd (by omega) z2) ?_ (hfs fs2 h4.frame rfl)
  refine ⟨hT.1, fun i hi ↦ (h4.same _ List.mem_cons_self _ (inRange_lt' ?_)).trans (hT.2 i hi)⟩
  have hs7 : (LeanVM.Prover.eqTable (sevenAt sp)).toList.length = 128 := by rw [ProverAsm.Mle.eqTable_eq, Array.length_toList, Array.size_ofFn, hlen]; rfl
  rw [ProverAsm.Bus.X64.Balance.Decompose.length_flatMap_toBytes, hs7] at hi
  exact hi

/-- **The draws**, from the sponge at 960 with no grind's challenge, and the tables' claims, six, at `q`. -/
theorem draws (h : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 [] d0 5423 own own σ' st) (hg : sp.ground = none) (hT : FsAt d0 (fr m0 960) sp) (h6 : WordAt d0 (fr m0 832) 8 6) (hq : WordAt d0 (fr m0 824) 8 q.toNat)
    (stop : ∀ st', Refused k s0 st' → R st')
    (cont : ∀ st' σ'' lines'' buf, Here rt S σ T pool wp tb cell sc blocks W m0 lines'' k s0 drawL d0 5585 ((buf, 3072) :: own) own σ'' st' → reg st'.data .rbx = q → BytesAt st'.data.dmem (fr m0 928) (drawAt sp 0).toBytes →
      WordAt st'.data.dmem (fr m0 1344) 8 128 → WordAt st'.data.dmem (fr m0 1352) 8 buf.toNat → WordAt st'.data.dmem (fr m0 1360) 8 128 → EsAt st'.data.dmem buf (LeanVM.Prover.eqTable (sevenAt sp)).toList →
      FsAt st'.data.dmem (fr m0 960) (drawn sp 8) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hroom := U.room
  have hT' : FsAt st.data.dmem (fr m0 960) sp := let ⟨B, hB, hat⟩ := hT
    ⟨B, hB, fun i hi ↦ (h.frame.byte rfl (by omega : 960 + 240 ≤ 2888) (by rwa [ProverAsm.Transcript.X64Tier.stateBytes_length hB] at hi)).trans (hat i hi)⟩
  refine go H hpl h.kept okFirst [] 0 rfl rfl h.pc (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) h.reach trivial ⟨tag_word hT' hg, trivial⟩ rfl trivial trivial trivial ⟨rfl, trivial⟩ rfl ⟨fun s1 G1 K1 ↦ ?_, trivial⟩
  have f1 : FrSame m0 [(960, 968)] st.data.dmem s1.data.dmem := FrSame.mono G1.frame rfl
  have o1 : OwnSame own d0 s1.data.dmem := same_leaf H h (fun _ h ↦ h) G1 rfl
  refine draw_step H U (n := 5436) (o := 928) (frSame_add (h.frame.mono (L' := drawL) rfl) f1 rfl) o1 (fun _ h ↦ h) K1 G1.pc.1 G1.pc.2 G1.reach (G1.regs.1.trans (frame_ptr H (rs := []) rfl 928)) (G1.regs.2.1.trans (frame_ptr H (rs := []) rfl 960)) (.inr rfl)
    (fs_keep hT' hg f1 rfl G1.words.1) hg fun s2 h2 _ _ _ b2 t2 w2 ↦ ?_
  have wd : ∀ {o v : Nat}, clear drawL o 8 = true → o + 8 ≤ 2888 → WordAt d0 (fr m0 o) 8 v → WordAt s2.data.dmem (fr m0 o) 8 v := fun hc ho hw ↦ h2.frame.word hc ho hw
  obtain ⟨hs, ha⟩ := got_only H h2.kept malloc_sym
  refine go H hpl h2.kept okSix [q, gotAddr "malloc"] 0 rfl rfl h2.pc hs ha (.inl rfl) h2.reach trivial ⟨wd rfl (Nat.le_of_ble_eq_true rfl) h6, wd rfl (Nat.le_of_ble_eq_true rfl) hq, got_word h2.kept malloc_sym, trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial
    ⟨rfl, trivial⟩ rfl ⟨fun s3 G3 K3 ↦ ?_, trivial⟩
  have f3 : FrSame m0 [] s2.data.dmem s3.data.dmem := FrSame.mono G3.frame rfl
  have o3 : OwnSame own d0 s3.data.dmem := same_leaf H h2 (fun _ h ↦ h) G3 rfl
  refine malloc_step H U.malloc (by omega) K3 G3.pc.1 (n := 168) (by rw [show reg s3.data .rdi = _ from G3.regs.2.1]; rfl) (by decide) G3.reach fun s4 σ4 own4 hown K4 A4 ↦ ?_
  have pc4 : s4.pc = Host.addrOf (k + 5443) := A4.pc.trans G3.pc.2
  have bx4 : reg s4.data .rbx = q := (A4.regs .rbx rfl).trans G3.regs.1
  by_cases h0 : reg s4.data .rax = 0
  · refine go H hpl (s0 := s4) K4 okNull [reg s4.data .rax, q] 0 rfl rfl pc4 (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) (.refl _) ⟨rfl, bx4, trivial⟩ trivial rfl trivial trivial trivial ⟨rfl, trivial, trivial⟩ rfl ⟨fun s5 G5 K5 ↦ ?_, fun s5 G5 K5 ↦ ?_, trivial⟩
    · exact .done _ (stop s5 (refused_malloc (i := 5442) (malloc_calls 5442 (by simp)) G5.pc.1 G5.regs.1 (G3.pc.2 ▸ A4.answered (· = 0) h0 s5 G5.reach)))
    · exact absurd ((isZ_iff G5.conds.1).mpr h0) (by decide)
  · refine go H hpl K4 okNull [reg s4.data .rax, q] 0 rfl rfl pc4 (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) A4.reach ⟨rfl, bx4, trivial⟩ trivial rfl trivial trivial trivial ⟨rfl, trivial, trivial⟩ rfl
      ⟨fun s5 G5 K5 ↦ absurd ((isZ_iff G5.conds.1).mp rfl) h0, fun s5 G5 K5 ↦ ?_, trivial⟩
    obtain ⟨-, -, rfl⟩ := hown.resolve_left fun hx ↦ h0 hx.1
    set p := reg s4.data .rax with hp
    have f5 : FrSame m0 [] s4.data.dmem s5.data.dmem := FrSame.mono G5.frame rfl
    have g5 : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 drawL d0 5445 ((p, 168) :: own) own σ4 s5 := by
      have h4 : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 drawL d0 5443 ((p, 168) :: own) own σ4 s4 := ⟨pc4, K4, frSame_add (frSame_add h2.frame f3 rfl) A4.frame rfl, o3.trans A4.blocks, A4.reach⟩
      exact h4.leaf H (fun _ hb ↦ List.mem_cons_of_mem _ hb) G5 K5 rfl rfl
    have f25 := frSame_add (frSame_add f3 A4.frame rfl) f5 rfl
    have w5 : WordAt s5.data.dmem (fr m0 960) 8 0 := f25.word rfl (by omega) w2
    have g1 := drawn_ground hg 1
    have t5 : FsAt s5.data.dmem (fr m0 960) (drawn sp 1) := fs_keep t2 g1 f25 rfl w5
    refine go H hpl g5.kept okBlock [p, q] 0 rfl rfl g5.pc (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) g5.reach ⟨(G5.regs.1 : reg s5.data _ = p), (G5.regs.2.1 : reg s5.data _ = q), trivial⟩ ⟨w5, trivial⟩ rfl trivial trivial trivial ⟨rfl, trivial⟩ rfl ⟨fun s6 G6 K6 ↦ ?_, trivial⟩
    have f6 : FrSame m0 [(960, 968)] s5.data.dmem s6.data.dmem := FrSame.mono G6.frame rfl
    have o6 : OwnSame own d0 s6.data.dmem := same_leaf H g5 (fun _ hb ↦ List.mem_cons_of_mem _ hb) G6 rfl
    obtain ⟨r1, r2, r3, r4, r5, -⟩ := G6.regs
    replace r1 : reg s6.data _ = p := r1
    replace r2 : reg s6.data _ = q := r2
    refine draw_step H U (n := 5463) (o := 480) (frSame_add g5.frame f6 rfl) o6 (fun _ hb ↦ List.mem_cons_of_mem _ hb) K6 G6.pc.1 G6.pc.2 G6.reach (r4.trans (frame_ptr H (rs := []) rfl 480)) (r5.trans (frame_ptr H (rs := []) rfl 960)) (.inl rfl)
      (fs_keep t5 g1 f6 rfl G6.words.1) g1 fun s7 h7 rr _ c7 b7 t7 w7 ↦ ?_
    refine seven_all H hpl U (p := p) hg (fun s8 h8 ↦ seven_table H hpl U h8 stop cont) 6 0 rfl ⟨h7, (rr .r15 rfl).trans r1, (rr .rbx rfl).trans r2, (rr .r14 rfl).trans (r3.trans (frame_ptr H (rs := []) rfl 968)),
      c7 rfl _ (scalar_keep (scalar_keep b2 f25 rfl (by omega)) f6 rfl (by omega)), b7, fun j hj ↦ absurd hj (Nat.not_lt_zero _), t7, w7⟩

end

#guard_axioms draws

end

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
