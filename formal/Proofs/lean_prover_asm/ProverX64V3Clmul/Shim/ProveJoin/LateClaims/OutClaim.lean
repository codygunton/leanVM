module

public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.OutSumRun
import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.OutSumWalks
import ProverAsm.Bus.X64.Balance.Decompose.Need
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The output claim is stored

`out_claim`: 5757 to 5841. The 27 elements of the table of the seven from the 48th go to a new block, `weights_of` gives their weights, the claim's twelve words are stored at 1712 of the frame, and the table of the seven is freed.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement hiding WordAt
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Bus.X64.BodyKit (KeptAt Home Seen OwnSame own_seen own_live own_nodup own_eq own_apart inRange_lt' clear)
open ProverAsm.Bus.X64.ProductsInto (limbW)
open ProverAsm.Model.KeccakGkr.Stage (weightsOf)
open LeanVM.Parameters

set_option linter.unusedSectionVars false
set_option Elab.async false

@[expose] public section

/-- The ranges of the frame that the code writes from 5585 to 5841. -/
abbrev claimL : List (Nat × Nat) := [(72, 80), (88, 96), (136, 152), (192, 208), (232, 240), (464, 504), (1712, 1808)]

/-- **The output claim's words**: the point at `q` (`np` elements), the output words' weights at `w`, the input words' at `v`, the value `z`. -/
def claimWords (np : Nat) (q w v : BitVec 64) (z : E) : List (BitVec 64) :=
  [BitVec.ofNat 64 np, q, BitVec.ofNat 64 np, BitVec.ofNat 64 1600, w, BitVec.ofNat 64 1600, BitVec.ofNat 64 4096, v, BitVec.ofNat 64 4096, limbW z 0, limbW z 1, limbW z 2]

end

public section

/-- The elements from the `k`-th on. -/
theorem esAt_drop {d : DataMem} {a : BitVec 64} {xs : List E} (h : EsAt d a xs) {k : Nat} (hk : k ≤ xs.length) (h0 : 24 * k < 2 ^ 64) : EsAt d (a + BitVec.ofNat 64 (24 * k)) (xs.drop k) := by
  have h1 : a.toNat + 24 * xs.length ≤ 2 ^ 64 := h.1
  have hl : (xs.drop k).length = xs.length - k := List.length_drop
  have hf : ((xs.take k).flatMap E.toBytes).length = 24 * k := by rw [ProverAsm.Bus.X64.Balance.Decompose.length_flatMap_toBytes, List.length_take]; congr 1; omega
  have e : xs.flatMap E.toBytes = (xs.take k).flatMap E.toBytes ++ (xs.drop k).flatMap E.toBytes := by rw [← List.flatMap_append, List.take_append_drop]
  refine ⟨?_, fun i hi ↦ ?_⟩
  · show (a + BitVec.ofNat 64 (24 * k)).toNat + _ ≤ _
    have : (a + BitVec.ofNat 64 (24 * k)).toNat ≤ a.toNat + 24 * k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h0]; exact Nat.mod_le _ _
    omega
  · have hi' : 24 * k + i < (xs.flatMap E.toBytes).length := by rw [e, List.length_append]; omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, h.2 _ hi']
    congr 1
    simp only [e]
    rw [List.getElem_append_right (by omega)]
    congr 1
    omega

theorem win_calls : 5759 ∈ [5442, 5624, 5759, 5943] := by decide

section
variable [Host] {rt : Runtime} {S Sr Sf : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k : Nat} {s0 st : MachineState} {R : MachineState → Prop} {d0 : DataMem} {buf q w To Ti : BitVec 64} {xs : List E} {z : E} {np : Nat}

variable (H : Home rt S σ T pool wp tb cell sc blocks [] W m0) (hpl : Placed peCode k) (U : OutUse rt S Sr Sf σ T pool wp tb cell sc blocks m0 To Ti)
  (V : WinUse S Sf σ T pool wp tb cell sc blocks m0 Ti inWinL LeanVM.Protocol.Verifier.inputWordWindows 27 4096)
include H hpl U V

/-- **The input words' weights, and the claim's words.** -/
theorem out_claim (h : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 claimL d0 5757 ((buf, 3072) :: own) own σ' st) (r1 : reg st.data .r15 = buf) (r2 : reg st.data .r14 = BitVec.ofNat 64 1600) (hz : SumIn z st.data)
    (hx : EsAt st.data.dmem buf xs) (hl : xs.length = 128) (w1 : WordAt st.data.dmem (fr m0 72) 8 (BitVec.ofNat 64 np).toNat) (w2 : WordAt st.data.dmem (fr m0 136) 8 q.toNat) (w3 : WordAt st.data.dmem (fr m0 88) 8 1600)
    (w4 : WordAt st.data.dmem (fr m0 232) 8 w.toNat) (w5 : WordAt st.data.dmem (fr m0 1344) 8 128) (stop : ∀ st', Refused k s0 st' → R st')
    (cont : ∀ st' σ'' v, Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 claimL d0 5841 ((v, 98304) :: own) own σ'' st' → FrWords m0 st'.data.dmem 1712 (claimWords np q w v z) →
      EsAt st'.data.dmem v (weightsOf LeanVM.Protocol.Verifier.inputWordWindows ((xs.drop 48).take 27) 4096).toList → v ≠ 0 ∧ v.toNat % 8 = 0 → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  let ws : List (BitVec 64 × Nat) := (buf, 3072) :: own
  have hb : (buf, 3072) ∈ ws := List.mem_cons_self
  have hk : ∀ c ∈ own, c ∈ ws := fun _ h ↦ List.mem_cons_of_mem _ h
  obtain ⟨hs, ha⟩ := got_only H h.kept malloc_sym
  refine go H hpl h.kept okW27 [gotAddr "malloc", 0, buf, 0, BitVec.ofNat 64 1600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, limbW z 0, limbW z 1, limbW z 2] 0 rfl rfl h.pc hs ha (.inl rfl) h.reach ⟨r1, r2, hz.top, trivial⟩ ⟨got_word h.kept malloc_sym, trivial⟩ rfl ⟨rfl, trivial⟩ trivial
    ⟨hz.ok rfl rfl, trivial⟩ ⟨rfl, trivial⟩ rfl ⟨fun s1 G1 K1 ↦ ?_, trivial⟩
  have f1 := frSame_add h.frame G1.frame (by rfl)
  have o1 := same_leaf H h hk G1 rfl
  have t1 : OwnSame ws st.data.dmem s1.data.dmem := same_leaf H h.rebase (fun _ h ↦ h) G1 rfl
  obtain ⟨g1, g2, g3, g4, -⟩ : reg s1.data .r15 = buf ∧ reg s1.data .r14 = BitVec.ofNat 64 1600 ∧ reg s1.data .r13 = limbW z 2 ∧ reg s1.data .rdi = BitVec.ofNat 64 648 ∧ True := G1.regs
  refine malloc_step H U.malloc U.deep K1 G1.pc.1 (n := 648) (by rw [g4]; rfl) (by decide) G1.reach fun s2 σ2 own2 hown K2 A2 ↦ ?_
  have pc2 : s2.pc = Host.addrOf (k + 5760) := A2.pc.trans G1.pc.2
  have f2 := frSame_add f1 A2.frame rfl
  have walk : ∀ {s : MachineState}, Reaches s s2 → _ := fun {s} (hre : Reaches s s2) ↦ go H hpl (s0 := s) (R := R) K2 okW27N [reg s2.data .rax, 0, buf, 0, BitVec.ofNat 64 1600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, limbW z 2] 0 rfl rfl pc2 (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) hre
    ⟨(A2.regs .r15 rfl).trans g1, (A2.regs .r14 rfl).trans g2, (A2.regs .r13 rfl).trans g3, rfl, trivial⟩ trivial rfl trivial trivial trivial ⟨rfl, trivial, trivial⟩ rfl
  by_cases h0 : reg s2.data .rax = 0
  · refine walk (.refl _) ⟨fun s3 G3 K3 ↦ ?_, fun s3 G3 K3 ↦ ?_, trivial⟩
    · exact .done _ (stop s3 (refused_malloc (i := 5759) (malloc_calls 5759 win_calls) G3.pc.1 G3.regs.1 (G1.pc.2 ▸ A2.answered (· = 0) h0 s3 G3.reach)))
    · exact absurd ((isZ_iff G3.conds.1).mpr h0) (by decide)
  refine walk A2.reach ⟨fun s3 G3 K3 ↦ absurd ((isZ_iff G3.conds.1).mp rfl) h0, fun s3 G3 K3 ↦ ?_, trivial⟩
  obtain ⟨-, -, rfl⟩ := hown.resolve_left fun hx ↦ h0 hx.1
  set p := reg s2.data .rax with hp
  have sub : ∀ c ∈ ws, c ∈ (p, 648) :: ws := fun _ h ↦ List.mem_cons_of_mem _ h
  have h2 : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 claimL d0 5760 ((p, 648) :: ws) own σ2 s2 := ⟨pc2, K2, f2, o1.trans (A2.blocks.sub hk), A2.reach⟩
  have h3 := h2.leaf H (fun c hc ↦ sub c (hk c hc)) G3 K3 rfl rfl
  have t3 : OwnSame ws st.data.dmem s3.data.dmem := (t1.trans A2.blocks).trans (same_leaf H (⟨pc2, K2, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, A2.reach⟩ : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 [] s2.data.dmem 5760 ((p, 648) :: ws) ws σ2 s2) sub G3 rfl)
  obtain ⟨j1, j2, j3, j4, -⟩ : reg s3.data .r15 = buf ∧ reg s3.data .r14 = BitVec.ofNat 64 1600 ∧ reg s3.data .r13 = limbW z 2 ∧ reg s3.data .rax = p ∧ True := G3.regs
  have hnw := (List.nodup_cons.mp (own_nodup K3)).1
  have hmw : (p, 648) ∈ (p, 648) :: ws := List.mem_cons_self
  have hne : (p, 648) ≠ (buf, 3072) := fun e ↦ (show ¬ (648 : Nat) = 3072 by decide) (congrArg Prod.snd e)
  refine go H hpl K3 okCopyI [p, buf, 0, 0, BitVec.ofNat 64 1600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, limbW z 2] 648 rfl rfl h3.pc (fun r hr ↦ ?_) (List.pairwise_cons.mpr ⟨fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact own_apart K3 hmw (sub _ hb) hne, List.pairwise_singleton _ _⟩)
    (.inr ⟨(p, 648), rfl, le_rfl, fun q hq ↦ ⟨_, hmw, hq⟩⟩) h3.reach ⟨reg_base j4 rfl, reg_base j1 rfl, j2, j3, trivial⟩ trivial rfl trivial trivial trivial ⟨rfl, trivial⟩ rfl ⟨fun s4 G4 K4 ↦ ?_, trivial⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact own_seen H K3 hmw
    · rw [List.mem_singleton.mp hr]; exact own_seen H K3 (sub _ hb)
  have f34 : FrSame m0 [(144, 152)] s3.data.dmem s4.data.dmem := FrSame.mono G4.frame rfl
  have o34 : OwnSame ws s3.data.dmem s4.data.dmem := fun c hc q hq ↦ G4.off q (K3.own_stk H (sub c hc) hq) fun r hr h1 b n hbn hin ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbn)
    have hin : p.toNat + 0 ≤ q.toNat ∧ q.toNat < p.toNat + 648 := hin
    have : InRange p 648 q := (inRange_iff (own_live K3 hmw).2.1).mpr ⟨by show p.toNat ≤ _; omega, hin.2⟩
    exact hnw (own_eq K3 hmw (sub c hc) this hq ▸ hc)
  have hx3 : EsAt s3.data.dmem buf xs := esAt_same t3 hb (by rw [hl]) hx
  have hl27 : ((xs.drop 48).take 27).length = 27 := by rw [List.length_take, List.length_drop]; omega
  have cp : EsAt s4.data.dmem p ((xs.drop 48).take 27) := by
    have hm := (own_live K3 (sub _ hb)).1
    have := copies_get (m0 := m0) (a := p) (b := buf) (d' := s4.data.dmem) (E := cCopyI.envAt k (ghosts m0 [p, buf, 0, 0, BitVec.ofNat 64 1600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, limbW z 2]) s3.data) rfl rfl 81 0 1152 G4.words.2
      fun i hi ↦ hm (1152 + i) (by simp only; omega)
    refine esAt_moved (esAt_take (esAt_drop hx3 (k := 48) (by omega) (by decide)) 27) (by rw [hl27]; exact (own_live K3 hmw).2.1) fun i hi ↦ ?_
    rw [hl27] at hi
    have := this i (by omega)
    rw [Nat.zero_add] at this
    rw [this, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, -⟩ := G4.regs
  replace q1 : reg s4.data .r15 = buf := q1.trans (ptr0_eval _ _)
  replace q2 : reg s4.data .r13 = limbW z 2 := q2
  replace q3 : reg s4.data .rbx = p := q3.trans (ptr0_eval _ _)
  refine weights_step H U.weights U.deep K4 G4.pc.1 G4.reach (fun s5 hr5 ha5 ↦ stop s5 (refused_sub weights_sub G4.reach G4.pc.1 hr5 ha5)) V.fn (by decide) V.ro V.got U.tables U.aligned V.table (words := (xs.drop 48).take 27) hmw hl27 (show 24 * 27 ≤ 648 by decide) cp (by rw [hl27]; exact V.fit) (by decide)
    (q4.trans (frame_ptr H (rs := [(p, 648), (buf, 3072)]) rfl 480)) q5 (q6.trans (ptr0_eval _ _)) q7 q8 fun s5 σ5 v K5 A5 z0 z1 z2 hE hp0 hp8 ↦ ?_
  have pc5 : s5.pc = Host.addrOf (k + 5813) := A5.pc.trans G4.pc.2
  have K5' : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ5 lines' ((p, 648) :: (buf, 3072) :: (v, 98304) :: own) s5.data := K5.perm ((List.Perm.swap (p, 648) (v, 98304) ((buf, 3072) :: own)).trans (List.Perm.cons _ (List.Perm.swap (buf, 3072) (v, 98304) own))).symm
  have f35 : FrSame m0 [(144, 152), (480, 504)] s3.data.dmem s5.data.dmem := frSame_add (f34.mono rfl) A5.frame rfl
  have h5 : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 claimL d0 5813 ((p, 648) :: (buf, 3072) :: (v, 98304) :: own) own σ5 s5 :=
    ⟨pc5, K5', frSame_add h3.frame f35 rfl, (h3.same.trans (o34.sub hk)).trans (A5.blocks.sub fun c hc ↦ sub c (hk c hc)), A5.reach⟩
  obtain ⟨hs, ha⟩ := got_only H K5' free_sym
  refine go H hpl K5' okInW [gotAddr "free", 0, buf, 0, 0, 0, p, BitVec.ofNat 64 4096, v, BitVec.ofNat 64 4096, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, limbW z 2] 0 rfl rfl pc5 hs ha (.inl rfl) A5.reach
    ⟨(A5.regs .r15 rfl).trans q1, (A5.regs .r13 rfl).trans q2, (A5.regs .rbx rfl).trans q3, trivial⟩ ⟨z0, z1, z2, got_word K5' free_sym, trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨rfl, trivial⟩ rfl ⟨fun s6 G6 K6 ↦ ?_, trivial⟩
  obtain ⟨y1, y2, y3, y4, y5, y6, -⟩ : reg s6.data .r15 = buf ∧ reg s6.data .r13 = limbW z 2 ∧ reg s6.data .rbp = BitVec.ofNat 64 4096 ∧ reg s6.data .r14 = v ∧ reg s6.data .r12 = BitVec.ofNat 64 4096 ∧ reg s6.data .rdi = p ∧ True := G6.regs
  refine Here.free H U.free U.deep (kp' := (buf, 3072) :: (v, 98304) :: own) (L := []) (d0 := s5.data.dmem) (kp := (p, 648) :: (buf, 3072) :: (v, 98304) :: own) ⟨h5.pc, h5.kept, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, h5.reach⟩ (fun _ h ↦ h) (fun c hc ↦ ⟨hc, List.mem_cons_of_mem _ hc⟩)
    G6 K6 rfl rfl y6 fun s7 σ7 h7 rr ww ↦ ?_
  have f13 : FrSame m0 [] s1.data.dmem s3.data.dmem := frSame_add A2.frame G3.frame (by rfl)
  have f17 : FrSame m0 [(144, 152), (480, 504)] s1.data.dmem s7.data.dmem := frSame_add (frSame_add (f13.mono rfl) f35 rfl) h7.frame rfl
  have f07 : FrSame m0 [(144, 152), (192, 208), (480, 504)] st.data.dmem s7.data.dmem := frSame_add (FrSame.mono G1.frame rfl) f17 rfl
  have f47 : FrSame m0 [(480, 504)] s4.data.dmem s7.data.dmem := frSame_add A5.frame h7.frame rfl
  have h7' : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 claimL d0 5818 ((buf, 3072) :: (v, 98304) :: own) own σ7 s7 :=
    ⟨h7.pc, h7.kept, frSame_add h5.frame h7.frame rfl, h5.same.trans (h7.same.sub fun c hc ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)), h7.reach⟩
  have v144 : WordAt s4.data.dmem (fr m0 144) 8 (BitVec.ofNat 64 1600).toNat := G4.words.1
  have v192 : WordAt s1.data.dmem (fr m0 192) 8 (limbW z 0).toNat := G1.words.1
  have v200 : WordAt s1.data.dmem (fr m0 200) 8 (limbW z 1).toNat := G1.words.2.1
  have n1 : WordAt s7.data.dmem (fr m0 72) 8 (BitVec.ofNat 64 np).toNat := f07.word rfl (by omega) w1
  have n2 : WordAt s7.data.dmem (fr m0 136) 8 q.toNat := f07.word rfl (by omega) w2
  have n3 : WordAt s7.data.dmem (fr m0 88) 8 (BitVec.ofNat 64 1600).toNat := f07.word rfl (by omega) w3
  have n4 : WordAt s7.data.dmem (fr m0 232) 8 w.toNat := f07.word rfl (by omega) w4
  have n5 : WordAt s7.data.dmem (fr m0 144) 8 (BitVec.ofNat 64 1600).toNat := f47.word rfl (by omega) v144
  have n6 : WordAt s7.data.dmem (fr m0 192) 8 (limbW z 0).toNat := f17.word rfl (by omega) v192
  have n7 : WordAt s7.data.dmem (fr m0 200) 8 (limbW z 1).toNat := f17.word rfl (by omega) v200
  have n8 : WordAt s7.data.dmem (fr m0 1344) 8 128 := f07.word rfl (by omega) w5
  obtain ⟨hs, ha⟩ := got_only H h7.kept free_sym
  refine go H hpl h7.kept okClaim [gotAddr "free", 0, buf, BitVec.ofNat 64 np, q, BitVec.ofNat 64 1600, w, BitVec.ofNat 64 4096, v, BitVec.ofNat 64 4096, BitVec.ofNat 64 1600, 0, 0, 0, 0, 0, 0, 0, limbW z 0, limbW z 1, limbW z 2] 0 rfl rfl h7.pc hs ha (.inl rfl) h7.reach
    ⟨(rr .r15 rfl).trans y1, (rr .r13 rfl).trans y2, (rr .rbp rfl).trans y3, (rr .r14 rfl).trans y4, (rr .r12 rfl).trans y5, trivial⟩
    ⟨n1, n2, n3, n4, n5, n6, n7, n8,
      got_word h7.kept free_sym, trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨rfl, trivial⟩ rfl ⟨fun s8 G8 K8 ↦ ?_, trivial⟩
  have rdi8 : reg s8.data .rdi = buf := G8.regs.1
  have f8 := frSame_add h7'.frame G8.frame (by rfl)
  refine Here.free H U.free U.deep (kp' := (v, 98304) :: own) (L := [(464, 480), (1712, 1808)]) (d0 := s7.data.dmem) (kp := (buf, 3072) :: (v, 98304) :: own) ⟨h7.pc, h7.kept, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, h7.reach⟩ (fun _ h ↦ h) (fun c hc ↦ ⟨hc, List.mem_cons_of_mem _ hc⟩)
    G8 K8 rfl rfl rdi8 fun s9 σ9 h9 rr9 ww9 ↦ ?_
  refine cont s9 σ9 v ⟨h9.pc, h9.kept, frSame_add h7'.frame h9.frame rfl, h7'.same.trans (h9.same.sub fun c hc ↦ List.mem_cons_of_mem _ hc), h9.reach⟩ (fun i hi ↦ ?_) ?_ ⟨hp0, hp8⟩
  · obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, -⟩ := G8.words
    have hi : i < 12 := hi
    interval_cases i
    exacts [ww9 _ _ (by omega) c0, ww9 _ _ (by omega) c1, ww9 _ _ (by omega) c2, ww9 _ _ (by omega) c3, ww9 _ _ (by omega) c4, ww9 _ _ (by omega) c5, ww9 _ _ (by omega) c6, ww9 _ _ (by omega) c7, ww9 _ _ (by omega) c8, ww9 _ _ (by omega) c9, ww9 _ _ (by omega) c10, ww9 _ _ (by omega) c11]
  · refine esAt_same (h9.same.sub fun c hc ↦ ?_) (own := [(v, 98304)]) (b := (v, 98304)) List.mem_cons_self (by rw [Array.length_toList]; exact Nat.le_of_eq (congrArg (24 * ·) ProverAsm.Verifier.X64.accW_size))
      (esAt_same (h7.same.sub fun c hc ↦ ?_) (own := [(v, 98304)]) (b := (v, 98304)) List.mem_cons_self (by rw [Array.length_toList]; exact Nat.le_of_eq (congrArg (24 * ·) ProverAsm.Verifier.X64.accW_size)) hE)
    · rw [List.mem_singleton.mp hc]; exact List.mem_cons_self
    · rw [List.mem_singleton.mp hc]; exact List.mem_cons_of_mem _ List.mem_cons_self

end

#guard_axioms out_claim

end

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
