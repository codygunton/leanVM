module

public import ProverAsm.Whir.Rec.OpenFirst.LocalZero
public import ProverAsm.Whir.Rec.OpenFirst.LocalModel
import ProverAsm.Whir.Rec.OpenFirst.Groups
import ProverAsm.Whir.Rec.OpenFirst.FillRow
import ProverAsm.Whir.Rec.OpenFirst.FillModel
import ProverAsm.Whir.Rec.Kit.Entry
import ProverAsm.Whir.Rec.Kit.Cuts
import ProverAsm.Commit.X64.Digests
import ProverAsm.Contract.Commit.Layout
import ProverAsm.Bus.X64.Kit
import all ProverAsm.Whir.Rec.OpenFirst.GroupWalks
import ProverAsm.Heavy

/-!
# The openings of level 0: the leaves of the local tree (x86-64)

- `ClimbAt`: the cut at the head of the loop over the levels (directive 3670), `t` levels done.
- `hash_leaves`: from directive 3606, where the zero blocks are hashed, the code makes the leaf hasher, hashes the rows, and comes to the loop over the levels.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Statement.Transcript (lanesBytes)
open ProverAsm.Statement.Keccak (LeafHashSpec LeafHasherAt leafStateAddr leafHashStack)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Merkle (permuteTimes flatStart zeroPrefix)
open ProverAsm.Commit.X64.Absorb (LevelAt)
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option linter.unusedSectionVars false
set_option maxRecDepth 10000

@[expose] public section

/-- The ranges of the frame that the local tree's code writes before its end. -/
def localL : List (Nat × Nat) := [(96, 104), (128, 136), (168, 184), (960, 1368), (3136, 3360)]

/-- **Directive 3670: `t` levels above the leaves are hashed**, each in its place in the buffer `lp` of `2 n - 1` nodes. `mG` is the state at directive 3557, `own1` the blocks held there. -/
structure ClimbAt [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp' tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 mG : MachineData) (qs : List Nat) (own1 : List (BitVec 64 × Nat))
    (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (lp : BitVec 64) (t : Nat) (m : MachineData) : Prop where
  mid : Mid rt S σ T pool wp' tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines ((lp, 32 * (2 * (leaves a qs).length - 1)) :: own1) mG localL ((a.ps, proverStateBytes) :: own1) recFrame m
  fresh : (lp, 32 * (2 * (leaves a qs).length - 1)) ∉ own1
  levels : ∀ l ≤ t, LevelAt m.dmem (localSt a qs l) l 0 ((leaves a qs).length / 2 ^ l) (lp + BitVec.ofNat 64 (32 * flatStart (leaves a qs).length l))
  w176 : FrWord m0 176 (2 * (leaves a qs).length - 1) m
  w168 : FrWord m0 168 (32 * (2 * (leaves a qs).length - 1)) m
  rbp : reg m .rbp = BitVec.ofNat 64 ((leaves a qs).length / 2 ^ t)
  r15 : reg m .r15 = BitVec.ofNat 64 (2 * (leaves a qs).length)
  r12 : reg m .r12 = BitVec.ofNat 64 t
  rbx : reg m .rbx = lp
  r13 : reg m .r13 = BitVec.ofNat 64 4

end

public section

/-- The low half of a small word. -/
theorem low_word {d : DataMem} {p : BitVec 64} {v : Nat} (h : ProverAsm.Runtime.WordAt d p 8 v) (hv : v < 256 ^ 4) : ProverAsm.Runtime.WordAt d p 4 v :=
  wordAt_of_digits hv fun i hi ↦ h.byte (Nat.lt_of_lt_of_le hi (by decide))

/-- The image's length, as the code computes it. -/
theorem image_num {j : Nat} (h1 : 1 ≤ j) (h8 : j ≤ 8) : BitVec.ofNat 64 (512 + (512 - 64 * j) / 136 * 18446744073709551480) = BitVec.ofNat 64 (512 - (512 - 64 * j) / 136 * 136) := by
  interval_cases j <;> decide

/-- **A state copied word by word.** -/
theorem copy_state {d d' : DataMem} {p p' : BitVec 64} {s : KeccakState} (h : BytesAt d p (lanesBytes s)) (hm : Mapped d p 200)
    (hw : ∀ i < 25, ProverAsm.Runtime.WordAt d' (p' + BitVec.ofNat 64 (8 * i)) 8 (wordOf d (p + BitVec.ofNat 64 (8 * i)) 8)) : BytesAt d' p' (lanesBytes s) := fun i hi ↦ by
  have hi' : i < 200 := Nat.lt_of_lt_of_le hi (lanes_le s)
  have e : ∀ q : BitVec 64, q + BitVec.ofNat 64 i = q + BitVec.ofNat 64 (8 * (i / 8)) + BitVec.ofNat 64 (i % 8) := fun q ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod]
  have h8 : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have hmw : Mapped d (p + BitVec.ofNat 64 (8 * (i / 8))) 8 := fun j hj ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hm _ (by omega)
  have h1 : ProverAsm.Runtime.WordAt d (p + BitVec.ofNat 64 (8 * (i / 8))) 8 _ := ⟨hmw, rfl⟩
  rw [← h i hi, e p', e p, (hw (i / 8) (by omega)).byte h8, h1.byte h8]

section
variable [Host] {rt : Runtime} {S Sk : Nat} {σ σ1 σ2 : RtState} {T : Nat} {pool wp' tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 mQ mG : MachineData} {own : List (BitVec 64 × Nat)} {k : Nat} {qs : List Nat} {v2 gc rc wc : Nat} {qp gp rp vp wp lp : BitVec 64} {lines : Nat → BitVec 64 × Nat} {s0 st : MachineState} {Q : MachineState → Prop}

/-- What stays over the local tree. -/
theorem GroupsAt.now (hG : GroupsAt rt S σ T pool wp' tb cell sc a m0 mQ own qp qs v2 σ1 lines gp rp vp wp gc rc wc mG) {own' : List (BitVec 64 × Nat)} {f : Nat} {m : MachineData} {L : List (Nat × Nat)}
    (hM : Mid rt S σ T pool wp' tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 σ2 lines own' mG L ((a.ps, proverStateBytes) :: (openBs qs wp vp rp gp wc rc gc ++ own)) f m) (h1 : missAll L stayR = true)
    (h2 : missAll L groupR = true) (h3 : missAll L liveR = true) : Stay a m0 qs v2 gp rp vp gc rc m ∧ GroupVec a m0 qs wp wc m ∧ Live a m0 qp qs rp m :=
  ⟨hG.stay.keep hM.frame h1 hM.same (by simp [openBs]) (by simp [openBs]) (by simp [openBs]) hM.r14, hG.groups.keep hM.frame h2 hM.same (by simp [openBs]), hG.live.keep hM.frame h3⟩

theorem leaf_site : ("_RNvMs2_NtCs1Q7I9Pn6ABD_14pcs_x86v3clmul6merkleNtB5_10LeafHasher4hash" : Label) = ProverAsm.Statement.Keccak.leafHashSym := rfl

private theorem copied_staged : ((List.range 25).all fun i ↦ hasWord t06s x06.S1 0 (3160 + 8 * i + 8) (.var (1000 + (1168 + 8 * i)))) = true := by decide +kernel
private theorem copied_direct : ((List.range 25).all fun i ↦ hasWord t06s x06.S2 0 (3152 + 8 * i + 8) (.var (1000 + (1168 + 8 * i)))) = true := by decide +kernel

set_option maxHeartbeats 1000000 in
/-- **The leaves of the local tree are hashed.** -/
theorem hash_leaves (hp : Placed recCode k) (hlh : LeafHashSpec rt Sk) (hn : leafHashStack Sk + (recFrame + 8) ≤ S)
    (hE : RecEntry rt S σ T pool wp' tb cell sc a W m0) (hI : RecImage S σ T pool wp' tb cell sc a m0) (htb : sc.tbs 0 = tb) (hsome : qs ≠ []) (hfew : qs.length ≤ 1000)
    (hG : GroupsAt rt S σ T pool wp' tb cell sc a m0 mQ own qp qs v2 σ1 lines gp rp vp wp gc rc wc mG)
    (hM : Mid rt S σ T pool wp' tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 σ2 lines ((lp, 32 * (2 * (leaves a qs).length - 1)) :: (openBs qs wp vp rp gp wc rc gc ++ own)) mG localL
      ((a.ps, proverStateBytes) :: (openBs qs wp vp rp gp wc rc gc ++ own)) recFrame st.data) (hfresh : (lp, 32 * (2 * (leaves a qs).length - 1)) ∉ openBs qs wp vp rp gp wc rc gc ++ own)
    (hpc : st.pc = Host.addrOf (k + 3606)) (hr : Reaches s0 st) (hbx : reg st.data .rbx = lp) (h13 : reg st.data .r13 = BitVec.ofNat 64 4) (h15 : reg st.data .r15 = BitVec.ofNat 64 (32 * (2 * (leaves a qs).length - 1)))
    (w2016 : FrWord m0 2016 512 st.data) (w96 : FrWord m0 96 (rowHasher a).zeroBlocks st.data) (w128 : FrWord m0 128 (8 * rowWordsOf a.nLanes) st.data) (w176 : FrWord m0 176 (2 * (leaves a qs).length - 1) st.data)
    (hs : BytesAt st.data.dmem (fr m0 1168) (lanesBytes (permuteTimes keccakF1600 (rowHasher a).zeroBlocks (Vector.replicate 25 0))))
    (cont : ∀ st', st'.pc = Host.addrOf (k + 3670) → ClimbAt rt S σ T pool wp' tb cell sc a m0 mG qs (openBs qs wp vp rp gp wc rc gc ++ own) σ2 lines lp 0 st'.data → Reaches s0 st' → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  have hfr : recFrame = 7816 := rfl
  have hS8 : recFrame + 8 ≤ S := Nat.le_trans (Nat.le_add_left _ _) hn
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := dom_facts hE
  obtain ⟨own1, hown1⟩ : ∃ o, o = openBs qs wp vp rp gp wc rc gc ++ own := ⟨_, rfl⟩
  obtain ⟨j, hj1, hj8, hj, -⟩ := row_bounds d4 d5
  obtain ⟨z1, z2, z3⟩ := hasher_eq hj hj8
  obtain ⟨n, hnn⟩ : ∃ n, n = (leaves a qs).length := ⟨_, rfl⟩
  have hn0 : 0 < n ∧ n ≤ 16000 := by
    have h1 := groups_pos (a := a) hsome
    have h2 := Nat.le_trans (groups_few (a := a) (qs := qs)) hfew
    rw [hnn, leaves_length, hG.cut]
    omega
  obtain ⟨hst, -, hlv⟩ := hG.now hM (by decide) (by decide) (by decide)
  rw [← hown1] at hM hfresh cont
  have mr : (rp, 8 * rc) ∈ own1 := by simp [hown1, openBs]
  have hrows := vec_cap hst.rows.1.1 hst.rows.2
  have hgl : (groupWords a qs).length = 8 * j * n := by rw [groupWords_length, hj, hnn]
  have hgl' : 8 * j * n ≤ 64 * 16000 := Nat.mul_le_mul (by omega) hn0.2
  rw [hgl] at hrows
  have hR0 : ∀ b ∈ (a.ps, proverStateBytes) :: own1, b = (a.ps, proverStateBytes) ∨ b ∈ (lp, 32 * (2 * (leaves a qs).length - 1)) :: own1 := fun b hb ↦ (List.mem_cons.mp hb).imp_right (List.mem_cons_of_mem _)
  have hM0 := Mid.start (L := localL) (R := (a.ps, proverStateBytes) :: own1) hM.kept
  have hMs := Mid.start (L := []) (R := (a.ps, proverStateBytes) :: own1) hM.kept
  have hMf := Mid.start (L := [(168, 176), (960, 1160), (3136, 3360)]) (R := (a.ps, proverStateBytes) :: own1) hM.kept
  let rs : List (BitVec 64) := [lp, BitVec.ofNat 64 4, BitVec.ofNat 64 (32 * (2 * (leaves a qs).length - 1))]
  have hA : Mid8At m0 [] t06s (mg m0 st.data [] rs []) := rfl
  let E0 := t06s.envAt k (mg m0 st.data [] rs []) st.data
  have g := fun {o v : Nat} (h : FrWord m0 o v st.data) ↦ gvw (A := t06s) (es := []) (rs := rs) (ws := []) (d := st.data) (k := k) h
  have w560 : FrWord m0 560 (8 * j * n) st.data := by rw [← hj, hnn]; exact hlv.rowsLen
  have w440 : FrWord m0 440 n st.data := hnn ▸ hlv.n
  have e1 : (NativeRustcX64.Sym.bin .add .W64 (.var 3016) (.bin .mul .W64 (.var 1096) (.lit 18446744073709551480))).eval E0 = BitVec.ofNat 64 (rowHasher a).image := by
    rw [z3, ← image_num hj1 hj8, ← z2]
    exact nv_add (g w2016) (nv_mul (g w96) _)
  have hib : (rowHasher a).image ≤ 512 ∧ 0 < (rowHasher a).image := by
    rw [z3]
    omega
  have q1 := nv_not (nv_lt e1 (b := .lit 16385) rfl (by omega) (by decide))
  have q2 := nv_not (nv_eq e1 (g w128) (by omega) (by omega))
  have e560 : (NativeRustcX64.Sym.bin .mul .W64 (.var 1560) (.lit 8)).eval E0 = BitVec.ofNat 64 (n * (8 * rowWordsOf a.nLanes)) := by
    refine (nv_mul (g w560) 8).trans (congrArg _ ?_)
    rw [hj]
    ring
  have hnb : n * (8 * rowWordsOf a.nLanes) = 8 * (8 * j * n) := by rw [hj]; ring
  -- The call of `LeafHasher::hash`, from a hasher of either form, and the way to the loop.
  have key : ∀ st1 : MachineState, Mid rt S σ T pool wp' tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 σ2 lines ((lp, 32 * (2 * (leaves a qs).length - 1)) :: own1) st.data localL ((a.ps, proverStateBytes) :: own1) (recFrame + 8) st1.data →
      st1.pc = Kraken.label! ProverAsm.Statement.Keccak.leafHashSym → retOf st1.data = Host.addrOf (k + 3668) → Reaches s0 st1 → reg st1.data .rdi = fr m0 3136 → reg st1.data .rsi = BitVec.ofNat 64 rp.toNat →
      reg st1.data .rdx = BitVec.ofNat 64 (n * (8 * rowWordsOf a.nLanes)) → reg st1.data .rcx = lp → reg st1.data .r8 = BitVec.ofNat 64 n → reg st1.data .rbx = lp → reg st1.data .r13 = BitVec.ofNat 64 4 → reg st1.data .rbp = BitVec.ofNat 64 n →
      FrWord m0 168 (32 * (2 * (leaves a qs).length - 1)) st1.data → FrWord m0 176 (2 * (leaves a qs).length - 1) st1.data → LeafHasherAt st1.data.dmem (fr m0 3136) (stagedOf a) (8 * rowWordsOf a.nLanes) (rowHasher a).image →
      BytesAt st1.data.dmem (leafStateAddr (fr m0 3136) (stagedOf a)) (lanesBytes (permuteTimes keccakF1600 (rowHasher a).zeroBlocks (Vector.replicate 25 0))) → Eventually (step1 Host.exe) Q st1 := by
    intro st1 hM1 hpc1 hret1 hr1 rdi rsi rdx rcx r8 rbx r13 rbp y168 y176 hhr hhs
    have hrows1 : ProverAsm.Statement.Commit.KsAt st1.data.dmem rp (groupWords a qs) := ((Eqs.ofOwn (hM1.same) (.inr ⟨(rp, 8 * rc), List.mem_cons_of_mem _ mr, rfl, by show 8 * _ ≤ 8 * _; rw [hgl]; omega⟩)).ks hst.rows.1.2)
    have hne : ((lp, 32 * (2 * (leaves a qs).length - 1)) : BitVec 64 × Nat) ≠ (rp, 8 * rc) := fun e ↦ hfresh (e ▸ mr)
    have hbytes : bytesOf st1.data.dmem rp (n * (8 * rowWordsOf a.nLanes)) = (groupWords a qs).flatMap K.toBytes := by
      have := ProverAsm.Commit.X64.bytesOf_of_bytesAt hrows1.2
      rwa [ProverAsm.Contract.Commit.length_flatMap_toBytes, hgl, ← hnb] at this
    refine leaf_call hE hI htb hM1.kept hlh hn hpc1 hr1 (b := (lp, 32 * (2 * (leaves a qs).length - 1))) (b' := (rp, 8 * rc)) List.mem_cons_self (List.mem_cons_of_mem _ mr) hne (cnt := n) (rb := 8 * rowWordsOf a.nLanes)
      (image := (rowHasher a).image) rdi (by rw [rsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]) (by rw [rdx, toNat64 (by omega)]) rcx (by rw [r8, toNat64 (by omega)]) hn0.1 (by omega) (by omega) ⟨hib.2, hib.1⟩
      (by show 32 * n ≤ 32 * _; rw [← hnn]; omega) (by show _ ≤ 8 * rc; omega) (by omega) hhr hhs fun st2 hpc2 hk2 hf2 hx2 hsv2 hd2 hr2 ↦ ?_
    rw [hbytes] at hd2
    rw [hret1] at hpc2
    have hlp : ∀ b ∈ (a.ps, proverStateBytes) :: own1, ∀ q, InRange b.1 b.2 q → ¬ InRange lp (32 * n) q := fun b hb q hq hx ↦ by
      have hx' : InRange lp (32 * (2 * (leaves a qs).length - 1)) q := Nat.lt_of_lt_of_le hx (by rw [← hnn]; omega)
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hM1.kept.own_ps H (b := (lp, 32 * (2 * (leaves a qs).length - 1))) List.mem_cons_self hx' hq
      · exact hfresh (live_eq hM1.kept.la (hM1.kept.own.live _ List.mem_cons_self) (hM1.kept.own.live _ (List.mem_cons_of_mem _ hb)) hx' hq ▸ hb)
    have hM2 : Mid rt S σ T pool wp' tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 σ2 lines ((lp, 32 * (2 * (leaves a qs).length - 1)) :: own1) st1.data [] ((a.ps, proverStateBytes) :: own1) recFrame st2.data :=
      ⟨⟨hk2, hf2, fun b hb q hq ↦ hx2 b ((List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) q hq (hlp b hb q hq)⟩, hsv2 .r14 rfl⟩
    have hM02 := (hM.next hM1 (by decide) fun _ h ↦ h).next hM2 (by decide) fun _ h ↦ h
    have hlev := leaves_level (d := st2.data.dmem) (X := lp) d4 d5 (by rw [← hnn]; exact hd2)
    have rbp2 : reg st2.data .rbp = BitVec.ofNat 64 n := (hsv2 .rbp rfl).trans rbp
    have hA2 : Mid8At m0 [] t68 (mg m0 st2.data [] [BitVec.ofNat 64 n] []) := rfl
    have hM20 := Mid.start (L := []) (R := (a.ps, proverStateBytes) :: (lp, 32 * (2 * (leaves a qs).length - 1)) :: own1) hM2.kept
    refine mid_walk8 H hAr hM20 hS8 hp x68 hA2 extra_nil .nil hpc2 (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨rbp2, trivial⟩ trivial trivial trivial ⟨trivial, trivial⟩ hr2
      ⟨fun st3 hl3 hr3 ↦ ?_, trivial⟩
    obtain ⟨hM3, -⟩ := mid_leaf8 (f' := recFrame) (o := 8) (lim := []) H hAr hM20 hS8 hA2 extra_nil .nil (fun b hb ↦ List.mem_cons.mp hb) hl3 rfl (by omega) rfl rfl trivial
    have f13 := hf2.trans hM3.frame
    refine cont st3 hl3.2.2 {
      mid := hM02.next hM3 (by decide) fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
      fresh := hfresh
      levels := fun l hl ↦ ?_
      w176 := f13.frWord y176 (by decide) (by decide)
      w168 := f13.frWord y168 (by decide) (by decide)
      rbp := by rw [Nat.pow_zero, Nat.div_one, ← hnn]; exact leaf_reg hl3 (v := .var 18) rfl
      r15 := by rw [← hnn]; exact (leaf_reg hl3 (v := .bin .mul .W64 (.var 18) (.lit 2)) rfl).trans ((nv_mul rfl 2).trans (by rw [Nat.mul_comm]))
      r12 := leaf_reg hl3 (v := .lit 0) rfl
      rbx := (leaf_reg hl3 (v := .reg .rbx) rfl).trans ((hsv2 .rbx rfl).trans rbx)
      r13 := (leaf_reg hl3 (v := .reg .r13) rfl).trans ((hsv2 .r13 rfl).trans r13) } hr3
    obtain rfl : l = 0 := by omega
    have ef : flatStart (leaves a qs).length 0 = 0 := Nat.sub_self _
    rw [ef, Nat.mul_zero, BitVec.add_zero, Nat.pow_zero, Nat.div_one]
    intro i hi
    obtain ⟨v, h1, h2⟩ := hlev i hi
    refine ⟨v, h1, (Eqs.ofOwn hM3.same (p := lp) (n := 32 * (2 * (leaves a qs).length - 1)) (.inr ⟨(lp, 32 * (2 * (leaves a qs).length - 1)), by simp, rfl, Nat.le_refl _⟩)).sub (o := 32 * i) (k := 32) (by omega) |>.bytes (Nat.le_of_eq (NativeProver.Transcript.length_digestBytes v)) h2⟩
  refine mid_walk8 H hAr hMs hS8 hp x06 hA extra_nil .nil hpc (us := [96, 2016, 128, 560, 224, 440] ++ (List.range 25).map fun i ↦ 1168 + 8 * i) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨hbx, h13, h15, trivial⟩
    trivial trivial trivial ⟨trivial, rfl, rfl, trivial⟩ hr ⟨fun st1 hl1 _ ↦ absurd (isT q1 hl1.2.1.1) (by omega), fun st1 hl1 hr1 ↦ ?_, fun st1 hl1 hr1 ↦ ?_, trivial⟩
  all_goals
    obtain ⟨hMf1, -⟩ := mid_leaf8 (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8), (0, 176, 184), (0, 968, 1168), (0, 3144, 3368)]) H hAr hMf hS8 hA extra_nil .nil hR0 hl1 rfl (by omega) (by decide +kernel) rfl
      ⟨.inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, trivial⟩
    have hM1 := hM0.next hMf1 (by decide) fun _ h ↦ h
    have wr : ∀ {o x : Nat} {v : NativeRustcX64.Sym}, FrWord m0 o (v.eval E0).toNat st1.data → v.eval E0 = BitVec.ofNat 64 x → x < 2 ^ 64 → FrWord m0 o x st1.data := fun {o x v} h1 h2 h3 ↦ by
      rwa [h2, toNat64 h3] at h1
    have hmap : Mapped st.data.dmem (fr m0 1168) 200 := fun i hi ↦ by
      have := slot_map H hAr hM.kept hS8 (i := 1168 + 8 + i) (by omega)
      rwa [show BitVec.ofNat 64 (1168 + 8 + i) = BitVec.ofNat 64 (1168 + 8) + BitVec.ofNat 64 i from BitVec.ofNat_add _ _, ← BitVec.add_assoc, base_slot] at this
    have y168 : FrWord m0 168 (32 * (2 * (leaves a qs).length - 1)) st1.data := wr (fr8 hA hl1 (o := 168) (v := .var 20) rfl) rfl (by omega)
    have y176 : FrWord m0 176 (2 * (leaves a qs).length - 1) st1.data := hMf1.frame.frWord w176 (by decide) (by decide)
    have w3144 : ProverAsm.Runtime.WordAt st1.data.dmem (fr m0 3136 + 8#64) 8 (8 * rowWordsOf a.nLanes) := by
      rw [show fr m0 3136 + 8#64 = fr m0 3144 from (fr_off 3136 8).symm]
      exact wr (fr8 hA hl1 (o := 3144) (v := .var 1128) rfl) (g w128) (by omega)
    have x3136 := (ptr8 (k := k) (d := st.data) hA 3136)
  · have hsg : stagedOf a = true := decide_eq_true (isT q2 hl1.2.1.2.1)
    refine key st1 hM1 hl1.2.2.1 hl1.2.2.2 hr1 ((leaf_reg hl1 (v := .ptr 0 3144) rfl).trans x3136) ((leaf_reg hl1 (v := .var 1224) rfl).trans (g hlv.rowsPtr)) ((leaf_reg hl1 rfl).trans e560)
      (leaf_reg hl1 (v := .var 18) rfl) ((leaf_reg hl1 (v := .var 1440) rfl).trans (g w440)) (leaf_reg hl1 (v := .var 18) rfl) (leaf_reg hl1 (v := .var 19) rfl) ((leaf_reg hl1 (v := .var 1440) rfl).trans (g w440)) y168 y176 ?_ ?_
    · refine ⟨?_, w3144, fun _ ↦ ?_⟩
      · rw [hsg]
        exact low_word (wr (x := 1) (fr8 hA hl1 (o := 3136) (v := .lit 1) rfl) rfl (by decide)) (by decide)
      · rw [show fr m0 3136 + 16#64 = fr m0 3152 from (fr_off 3136 16).symm]
        exact wr (fr8 hA hl1 (o := 3152) (v := .bin .add .W64 (.var 3016) (.bin .mul .W64 (.var 1096) (.lit 18446744073709551480))) rfl) e1 (by omega)
    · rw [hsg, show leafStateAddr (fr m0 3136) true = fr m0 3160 from (fr_off 3136 24).symm]
      refine copy_state hs hmap fun i hi ↦ ?_
      have := wr (fr8 hA hl1 (List.all_eq_true.mp copied_staged i (List.mem_range.mpr hi))) (gvw (A := t06s) (es := []) (rs := rs) (ws := []) (mA := st.data) (d := st.data) (k := k) (o := 1168 + 8 * i) ⟨fun t ht ↦ ?_, rfl⟩) (fv_lt (mA := st.data) _)
      · rw [show fr m0 1168 + BitVec.ofNat 64 (8 * i) = fr m0 (1168 + 8 * i) from (fr_off 1168 (8 * i)).symm, show fr m0 3160 + BitVec.ofNat 64 (8 * i) = fr m0 (3160 + 8 * i) from (fr_off 3160 (8 * i)).symm]
        exact this
      · rw [fr_off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hmap _ (by omega)
  · have hsg : stagedOf a = false := decide_eq_false (isF q2 hl1.2.1.1)
    refine key st1 hM1 hl1.2.2.1 hl1.2.2.2 hr1 ((leaf_reg hl1 (v := .ptr 0 3144) rfl).trans x3136) ((leaf_reg hl1 (v := .var 1224) rfl).trans (g hlv.rowsPtr)) ((leaf_reg hl1 rfl).trans e560)
      (leaf_reg hl1 (v := .var 18) rfl) ((leaf_reg hl1 (v := .var 1440) rfl).trans (g w440)) (leaf_reg hl1 (v := .var 18) rfl) (leaf_reg hl1 (v := .var 19) rfl) ((leaf_reg hl1 (v := .var 1440) rfl).trans (g w440)) y168 y176 ?_ ?_
    · refine ⟨?_, w3144, fun h ↦ absurd h (by rw [hsg]; decide)⟩
      rw [hsg]
      exact low_word (wr (x := 0) (fr8 hA hl1 (o := 3136) (v := .lit 0) rfl) rfl (by decide)) (by decide)
    · rw [hsg, show leafStateAddr (fr m0 3136) false = fr m0 3152 from (fr_off 3136 16).symm]
      refine copy_state hs hmap fun i hi ↦ ?_
      have := wr (fr8 hA hl1 (List.all_eq_true.mp copied_direct i (List.mem_range.mpr hi))) (gvw (A := t06s) (es := []) (rs := rs) (ws := []) (mA := st.data) (d := st.data) (k := k) (o := 1168 + 8 * i) ⟨fun t ht ↦ ?_, rfl⟩) (fv_lt (mA := st.data) _)
      · rw [show fr m0 1168 + BitVec.ofNat 64 (8 * i) = fr m0 (1168 + 8 * i) from (fr_off 1168 (8 * i)).symm, show fr m0 3152 + BitVec.ofNat 64 (8 * i) = fr m0 (3152 + 8 * i) from (fr_off 3152 (8 * i)).symm]
        exact this
      · rw [fr_off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hmap _ (by omega)

end

end

#guard_axioms hash_leaves

end ProverAsm.Whir.Rec.OpenFirst
