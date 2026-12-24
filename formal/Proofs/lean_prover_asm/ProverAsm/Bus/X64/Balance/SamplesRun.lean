module

public import ProverAsm.Bus.X64.Balance.SamplesCall

/-!
# `leaf::prove_balance`: the samples' run (432 to 776)

`malloc432`: `w`'s block from `malloc(384)`, null or a new live block apart from the tuples' and the layouts';
`samples_step`: from `c437`, the null block panics, else seventeen calls of `duplex` (`sample_call`) to `cB`;
`samples_from432` chains them. `rc_kept`: the round constants as at the entry at a cut over the start's regions.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.LeafLayout ProverAsm.Bus.X64
open ProverAsm.Model.Bus.Balance
open ProverAsm.Statement.TranscriptTier (FsAt RcAt rcSize duplexStack duplexed DuplexSpec DuplexPre)
open ProverAsm.Transcript.X64Tier (LimbsAt sampledN_ground sampledN_duplex getD_sampledN_succ getD_sampledN_last
  sampled_none limbsAt_of)
open ProverAsm.Commit.X64 (toNat_sub_ofNat unm_of_kept)
open ProverX64V3Clmul.Bus ProverX64V3Clmul.Bus.LeafProveBalance

local notation "rcAddr" => ProverAsm.Statement.TranscriptTier.rcAddr

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **After `malloc`** (437): `w`'s block null, or the samples' facts before any draw. -/
def P437 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)
    (Q : (Nat → BitVec 64) → Prop) (n : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 79 = 0 ∨ PSm rt σ0 m0 a Q n 0 g d

/-- **The first sample** (437 to 459): `w`'s block null panics, else the first call of `duplex`, `w`'s region born. -/
theorem step437 (hp : Placed code k) (hD : DuplexSpec) (h : BalancePre rt S σ0 T pool wp cell sc a m0)
    (hS : fsz ≤ S) (hDS : duplexStack + fsz ≤ S) {Q : (Nat → BitVec 64) → Prop}
    (hQ : ∀ g g' : Nat → BitVec 64, (∀ i < 78, g' i = g i) → Q g → Q g') {n : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c437 (P437 rt σ0 m0 a Q n) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g',
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cS 1) (PSm rt σ0 m0 a Q n 1) g' st') st := by
  refine At2.walk hp hA (cuts := cutsS) (jt := jumpTargets) w437 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm w437_rsp (by decide) hpc).mono fun _ h => .inl h,
      fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have h79 : g 79 ≠ 0 := nz_cond hc.1
  exact (sample_call hD h hS hDS hQ (o := 280) (.inl rfl) (A := c437) (B := cS 1) (rest := []) (List.append_nil rsS).symm
    (.inr ⟨rfl, rfl⟩) rfl rfl rfl rfl rfl hA (hA.p.resolve_left h79) (by decide) hm hpc e437.1 e437.2.1 e437.2.2.1
    e437.2.2.2).mono fun _ h => .inr h

/-- **Sample `kk`'s step** (`1 ≤ kk ≤ 16`): from `cS kk`, the walk to the next call of `duplex`, then `B`. -/
theorem stepS (hp : Placed code k) (hD : DuplexSpec) (h : BalancePre rt S σ0 T pool wp cell sc a m0)
    (hS : fsz ≤ S) (hDS : duplexStack + fsz ≤ S) {Q : (Nat → BitVec 64) → Prop}
    (hQ : ∀ g g' : Nat → BitVec 64, (∀ i < 78, g' i = g i) → Q g → Q g') {n kk o : Nat} (hk : 1 ≤ kk ∧ kk ≤ 16)
    (ho : o = 280 ∨ o = 1224) {B : Cut2} (hrsB : B.rs = rsW) (hbnB : B.born = [7, 8])
    (halB : B.aliases = [(.var 30, 7, 0), (.var 79, 8, 0)]) (hbdB : B.bounds = alignS) (hret : (cS kk).ret = B.i)
    {cs : List (SBool × Bool)} {Sy : SState}
    (hw : run code jumpTargets cutsS (cS kk).i (cS kk).S =
      some [⟨cs, Sy, .call ProverAsm.Statement.TranscriptTier.duplexSym B.i⟩])
    (hok : callOk2 [] [] (resD o kk) (cS kk) B 9 Sy (limS kk) (climD o) [] = true)
    (hcov : ((cS kk).dirty ++ limS kk ++ climD o).all (covered [] (exOf [] (resD o kk)) (cS kk) B) = true)
    (hwr : writesWithin Sy (limS kk) = true) (hleaf : drawOk o Sy = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cS kk) (PSm rt σ0 m0 a Q n kk) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B (PSm rt σ0 m0 a Q n (kk + 1)) g' st') st := by
  have hlim : ∀ q ∈ limS kk, q = (0, 0, fsz) ∨ q = (7, 0, 8) ∨ (q.1 = 8 ∧ q.2.2 ≤ 384) := fun q hq => by
    simp only [limS, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨rfl, by dsimp only; omega⟩)
  refine At2.walk hp hA (cuts := cutsS) (jt := jumpTargets) hw ⟨?_, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ =>
    sample_call hD h hS hDS hQ ho (A := cS kk) (B := B) (rest := [(79, 384)]) rfl (.inl ⟨rfl, rfl⟩) rfl hrsB hbnB
      halB hbdB hA hA.p hlim hm hpc hok hcov hwr hleaf, trivial⟩
  show (Host.addrOf (k + (cS kk).ret)).toBitVec = (Host.addrOf (k + B.i)).toBitVec
  rw [hret]

/-- **Sample `kk`'s step** (`1 ≤ kk ≤ 15`): from `cS kk` to `cS (kk + 1)`. -/
theorem stepMid (hp : Placed code k) (hD : DuplexSpec) (h : BalancePre rt S σ0 T pool wp cell sc a m0)
    (hS : fsz ≤ S) (hDS : duplexStack + fsz ≤ S) {Q : (Nat → BitVec 64) → Prop}
    (hQ : ∀ g g' : Nat → BitVec 64, (∀ i < 78, g' i = g i) → Q g → Q g') {n kk : Nat} (hk : 1 ≤ kk ∧ kk ≤ 15)
    {cs : List (SBool × Bool)} {Sy : SState}
    (hw : run code jumpTargets cutsS (cS kk).i (cS kk).S =
      some [⟨cs, Sy, .call ProverAsm.Statement.TranscriptTier.duplexSym (cS (kk + 1)).i⟩])
    (he : callOk2 [] [] (resD 280 kk) (cS kk) (cS (kk + 1)) 9 Sy (limS kk) (climD 280) [] = true ∧
      ((cS kk).dirty ++ limS kk ++ climD 280).all (covered [] (exOf [] (resD 280 kk)) (cS kk) (cS (kk + 1))) = true ∧
      writesWithin Sy (limS kk) = true ∧ drawOk 280 Sy = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cS kk) (PSm rt σ0 m0 a Q n kk) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g',
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cS (kk + 1)) (PSm rt σ0 m0 a Q n (kk + 1)) g' st') st :=
  (stepS hp hD h hS hDS hQ ⟨hk.1, by omega⟩ (.inl rfl) rfl rfl rfl rfl
    (by show (if kk < 16 then 459 + 20 * kk else 776) = 439 + 20 * (kk + 1)
        simp only [show kk < 16 by omega, ↓reduceIte]; omega)
    hw he.1 he.2.1 he.2.2.1 he.2.2.2 hA).mono fun _ h => .inr h

/-- **The samples** (437 to 776): from `c437`, at `cB` after seventeen draws (`w`'s sixteen and `β`), or a stop. -/
theorem samples_step (hp : Placed code k) (hD : DuplexSpec) (h : BalancePre rt S σ0 T pool wp cell sc a m0)
    (hS : fsz ≤ S) (hDS : duplexStack + fsz ≤ S) {Q : (Nat → BitVec 64) → Prop}
    (hQ : ∀ g g' : Nat → BitVec 64, (∀ i < 78, g' i = g i) → Q g → Q g') {n : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c437 (P437 rt σ0 m0 a Q n) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g',
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) cB (PSm rt σ0 m0 a Q n 17) g' st') st := by
  have step := fun {kk : Nat} (hk : 1 ≤ kk ∧ kk ≤ 15) {cs : List (SBool × Bool)} {Sy : SState} hw he
    {g : Nat → BitVec 64} {st : MachineState} hA =>
    stepMid hp hD h hS hDS hQ (n := n) (kk := kk) (cs := cs) (Sy := Sy) hk hw he (g := g) (st := st) hA
  refine Eventually.bind (step437 hp hD h hS hDS hQ hA)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨le_refl _, by decide⟩ wS1 eS1 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS2 eS2 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS3 eS3 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS4 eS4 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS5 eS5 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS6 eS6 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS7 eS7 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS8 eS8 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS9 eS9 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS10 eS10 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS11 eS11 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS12 eS12 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS13 eS13 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS14 eS14 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS15 eS15 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  exact (stepS hp hD h hS hDS hQ ⟨by decide, le_refl _⟩ (.inr rfl) rfl rfl rfl rfl rfl wS16 eS16.1 eS16.2.1
    eS16.2.2.1 eS16.2.2.2 hB).mono fun _ r => .inr r

/-- **The round constants as at the entry** at a cut whose regions begin with the start's and whose dirty ranges lie
in the frame, the result or a born region. -/
theorem rc_kept (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c P g st) {rest : List (Nat × Nat)}
    (hrs : c.rs = rsF ++ rest) (hl : c.labels = labsF)
    (hd : ∀ q ∈ c.dirty, (q.1 = 0 ∧ q.2.2 ≤ fsz + 72) ∨ (q.1 = 1 ∧ q.2.2 ≤ 120) ∨
      (q.1 ∈ c.born ∧ ∃ j n, c.rs[q.1]? = some (j, n) ∧ q.2.2 ≤ n)) : RcAt st.data.dmem := by
  intro i hi
  have hi' : i < rcSize := (show ProverAsm.Statement.Keccak.rcBytes.length = rcSize from rfl) ▸ hi
  obtain ⟨hoff, hown, -⟩ := rc_region h
  have hin : InRange rcAddr rcSize (rcAddr + BitVec.ofNat 64 i) := ProverAsm.Transcript.X64Tier.inRange_add _ hi'
  have hret := offStack_not_ret h hoff hi'
  have hm0 := (pre_ps h).2.2 i hi
  have hmap : (m0.dmem.get? (rcAddr + BitVec.ofNat 64 i)).isSome := by rw [hm0]; rfl
  have hreg := pre_regsRc h
  have hapx : ∀ x ∈ preRs m0 a, ¬InRange x.1 x.2 (rcAddr + BitVec.ofNat 64 i) := fun x hx =>
    have hx' : x ∈ preRs m0 a ++ balanceBlocks m0 a ++ ProverAsm.Statement.tableRegions ProverAsm.Statement.Bus.balanceRodata :=
      List.mem_append_left _ (List.mem_append_left _ hx)
    not_inRange_of_apart ((List.pairwise_append.mp hreg.2).2.2 x hx' _ (List.mem_singleton_self _))
      (hreg.1 x (List.mem_append_left _ hx')).1.1 hoff.1 hin
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsc0, -⟩ := id h
  have hsc : ¬InRegions (sc.regions T) (rcAddr + BitVec.ofNat 64 i) := fun hs =>
    hsc0 _ hs ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)), hin⟩
  have hpool := ((pre_safe h) (rcAddr, rcSize)
    (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) i hi').2
  rw [← hm0]
  refine byte_kept h hS hA hrs hl hd (fun ⟨x, hx, hq⟩ => hapx x ?_ hq) (hown i hi') hret
    (not_out_of (hown i hi') hsc hpool (fun ⟨x, hx, hq⟩ => hapx x
      (List.mem_append_right _ (List.mem_cons_of_mem _ hx)) hq) hret hmap) hmap
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

/-- **`LysAt` across a leaf that writes the entry's stack, then a call into the runtime** (`RtPost`, its gift on the
entry's stack), the live blocks kept: the tuples' and the layouts' blocks none of their bytes. -/
theorem LysAt.rtCall (h : BalancePre rt S σ0 T pool wp cell sc a m0) {Sr : Nat} (hSr : Sr + fsz ≤ S) {n l : Nat}
    {σ σ2 : RtState} {g : Nat → BitVec 64} {d d1 d2 : MachineData} (hL : LysAt rt σ0 m0 a n l σ g d)
    (hs1 : SameOutside d.dmem d1.dmem (scratchRet m0 S)) (hk1 : Kept d.dmem d1.dmem)
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) {G : BitVec 64 → Prop} (hpost : RtPost rt Sr σ σ2 G d1 d2)
    (hG : ∀ x, G x → scratchRet m0 S x) (hrt2 : RtAt rt σ0 m0 σ2 d2) (hlive : ∀ b ∈ σ.live, b ∈ σ2.live)
    (hdf : d2.df = false) : LysAt rt σ0 m0 a n l σ2 g d2 := by
  obtain ⟨-, hargs, h33, h16, h27, h40, htup, hrt, hlv, hnb33, hlays⟩ := hL
  have hnr : ∀ {x : BitVec 64}, (σ0.own x ∨ Unm m0 x) → ¬scratchRet m0 S x := fun hx hr => by
    obtain ⟨hm, hn⟩ := ret_entry h hr
    rcases hx with ho | hu
    · exact hn ho
    · unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at hm; cases hm
  have hbyte : ∀ {b : BitVec 64} {m : Nat}, NewBlk σ0 m0 σ d b m → ∀ i < m,
      d2.dmem.get? (b + BitVec.ofNat 64 i) = d.dmem.get? (b + BitVec.ofNat 64 i) := fun hb i hi =>
    (hpost.2.2.2.1 _ fun hc => by
      rcases hc with ho | hsc | hg | hu
      · exact (hb.2.2 i hi).2 ho
      · exact hnr (hb.2.2 i hi).1 (scratch_below h hSr hd hsc).1
      · exact hnr (hb.2.2 i hi).1 (hG _ hg)
      · have := hk1 _ (hb.1 i hi); rw [Option.isNone_iff_eq_none.mp hu] at this; cases this).trans
      (hs1 _ (hnr (hb.2.2 i hi).1))
  have hnew : ∀ {b : BitVec 64} {m : Nat}, NewBlk σ0 m0 σ d b m → NewBlk σ0 m0 σ2 d2 b m := fun {b m} hb =>
    ⟨fun i hi => by rw [hbyte hb i hi]; exact hb.1 i hi, hb.2.1, fun i hi => ⟨(hb.2.2 i hi).1, fun ho => by
      rcases hpost.2.2.2.2.1 _ ho with h1 | h1 | h1
      · exact (hb.2.2 i hi).2 h1
      · have := hk1 _ (hb.1 i hi); rw [Option.isNone_iff_eq_none.mp h1] at this; cases this
      · exact hnr (hb.2.2 i hi).1 (hG _ h1)⟩⟩
  refine ⟨hdf, hargs, h33, h16, h27, h40, fun j hj => ?_, hrt2, hlive _ hlv, hnew hnb33, fun j hj => ?_⟩
  · obtain ⟨t1, t2⟩ := htup j hj
    refine ⟨UsizeAt.of_eq t1 fun i hi => ?_, UsizeAt.of_eq t2 fun i hi => ?_⟩ <;>
      (rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hbyte hnb33 _ (by omega))
  · obtain ⟨l0, l2, l3, lu, lb⟩ := hlays j hj
    refine ⟨l0, l2, l3, LayoutOf.StackOffsets.UsizesAt.of_eq lu fun i hi => ?_,
      lb.imp id fun hb => ⟨hlive _ hb.1, hnew hb.2⟩⟩
    rw [offsets_len] at hi
    rcases lb with he | ⟨-, hb⟩
    · rw [he] at hi; exact absurd hi (Nat.not_lt_zero _)
    · exact hbyte hb i hi

/-- **After `check_bus_shape`** (432): the three layouts, and `Q`. -/
def P432 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)
    (Q : (Nat → BitVec 64) → Prop) (n : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PLy rt σ0 m0 a n 3 g d ∧ Q g

omit [Host] in
theorem gC_rax79 [Kraken.Labels] (env : Env) (d : MachineData) {i : Nat} (hi : i ≠ 79) :
    gC [] [(.rax, 79)] [] env d i = env.vars i := by
  have hf : ([(Reg64.rax, 79)] : List (Reg64 × Nat)).find? (fun q => q.2 == i) = none := by
    simp only [List.find?_cons, List.find?_nil]
    rw [show (79 == i) = false from beq_false_of_ne (Ne.symm hi)]
  unfold gC
  rw [hf, List.find?_nil]
  rfl

/-- **`w`'s `malloc`** (432 to 437): `w`'s block, null or a new live block apart from the others. -/
theorem malloc432 (hp : Placed code k) {Sr : Nat} (hmal : MallocSpec rt Sr)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) (hSr : Sr + fsz ≤ S)
    {Q : (Nat → BitVec 64) → Prop} (hQ : ∀ g g' : Nat → BitVec 64, (∀ i < 78, g' i = g i) → Q g → Q g') {n : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c432 (P432 rt σ0 m0 a Q n) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c437 (P437 rt σ0 m0 a Q n) g' st') st := by
  have hfz : fsz = 2464 := rfl
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨⟨σ, hL, hpk⟩, hq⟩ := hA.p
  have hrc := rc_kept h hS hA (rest := [(30, 240)]) rfl rfl fun q hq => by
    simp only [c432, dirtyF, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl ⟨rfl, by decide⟩
    · exact .inr (.inl ⟨rfl, le_refl _⟩)
    · exact .inr (.inr ⟨by decide, 30, 240, rfl, le_refl _⟩)
  have hfs : FsAt st.data.dmem (psOf m0) a.ps.sponge := by
    obtain ⟨B, hB, hat⟩ := (pre_ps h).1.1
    refine ⟨B, hB, fun i hi => ?_⟩
    have h240 := ProverAsm.Transcript.X64Tier.stateBytes_length hB
    rw [hpk.2 _ (ps240_in (ProverAsm.Transcript.X64Tier.inRange_add _ (by omega))), hat i hi]
  refine At2.walk hp hA (cuts := cutsS) (jt := jumpTargets) w432 ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have h0 : c432.rs[0]? = some (17, fsz + 72) := rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hw : writesWithin w432.S0 [(0, 0, fsz)] = true := e432.2.2
  have hrsp := call_rsp hA h0 hm w432_args.2
  have hs1 := hm.sameOutside_within hA.wf hw
  have hrt1 := rtAt_leaf h hS hA h0 hm hw hL.2.2.2.2.2.2.2.1
  have hs1 : SameOutside st.data.dmem st1.data.dmem (scratchRet m0 S) :=
    (hm.sameOutside_within hA.wf hw).mono fun p hp => (frame_lim h hS hA h0 hp).1
  have h30 := g30_eq h hL.2.1
  have hPc := callee_rtPre h hSr hrsp hk0 hrt1
  have hrdi : (reg st1.data .rdi).toNat = 384 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ w432_args.1]; rfl
  have hreg : ∀ (r : Nat) (b : BitVec 64) (m : Nat), (c432.envAt k g st.data).regions[r]? = some (b, m) →
      ∀ i < m, ¬σ.own (b + BitVec.ofNat 64 i) ∧ (r = 0 ∨ ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) := by
    intro r b m hr i hi
    have hrA : (c432.regions g)[r]? = some (b, m) := hr
    rcases Nat.lt_or_ge r 7 with h7 | h7
    · have hr' : (startRegions m0)[r]? = some (b, m) := by
        rw [← regions_rsF hA (rest := [(30, 240)]) rfl rfl h7]; exact hrA
      obtain ⟨hno, hst⟩ := start_regions_ok h hS r b m hr' i hi
      exact ⟨entry_not_own hrt1 (((start_facts h hS).1 _ (List.mem_of_getElem? hr')).2.1 i hi) hno, hst⟩
    rcases Nat.lt_or_ge r 8 with h8 | h8
    · obtain rfl : r = 7 := by omega
      rw [Cut.regions_get] at hrA
      simp only [c432, rsS, rsF_eq, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrA
      obtain ⟨rfl, rfl⟩ := hrA
      rw [h30]
      have hp := ps240_in (a := a) (ProverAsm.Transcript.X64Tier.inRange_add (psOf m0) hi)
      exact ⟨ps_not_own h hrt1 hp, .inr (ps_facts h hp).2.1⟩
    · rw [Cut.regions_get, List.getElem?_eq_none] at hrA
      · cases hrA
      · simp only [c432, rsS, rsF_eq, List.length_append, List.length_cons, List.length_nil]; omega
  refine Eventually.mono (At2.call (B := c437) (H' := Hp σ0 m0) (P' := P437 rt σ0 m0 a Q n) hA hm hpc (hmal σ)
    ⟨hPc, by rw [hrdi]; decide, hm.df.trans hL.1⟩ rfl (σ := []) (res := [(.rax, 79)]) (resM := []) (p := 8) (lim := limE) (clim := [])
    (cp := []) (Rc := fun q => σ.own q ∨ scratch st1.data Sr q ∨ False ∨ (st1.data.dmem.get? q).isNone) e432.1 ?_)
    fun st2 h2 => ⟨_, h2⟩
  rintro st2 ⟨⟨σ1, hal⟩, hdf2⟩
  have hpost := hal.1
  rw [hrdi] at hal
  set g' := gC [] [(.rax, 79)] [] (c432.envAt k g st.data) st2.data with hg'
  have e' : ∀ i, i ≠ 79 → g' i = g i := fun i hi => gC_rax79 _ _ hi
  have e79 : g' 79 = reg st2.data .rax := by simp [hg', gC]
  have hrt2 : RtAt rt σ0 m0 σ1 st2.data := ⟨hpost.2.1, ⟨hpost.2.2.1, hpost.2.2.2.2.2⟩, fun x hx => by
    rcases hpost.2.2.2.2.1 x hx with h1 | h1 | h1
    · exact hrt1.2.2 x h1
    · exact .inr (unm_of_kept hk0 h1)
    · exact h1.elim⟩
  have hlive : ∀ b ∈ σ.live, b ∈ σ1.live := fun b hb => by
    rcases hal.2 with ⟨-, hl⟩ | ⟨-, -, -, hl⟩ <;> rw [hl]
    · exact hb
    · exact List.mem_cons_of_mem _ hb
  have hpk2 := (hpk.leaf h hS hA h0 hm hw).rtCall h hSr hrt1 hrsp hpost (fun _ _ h => h) hlive hk0
  refine ⟨rt_call_eff h hSr hA h0 hrsp hk1 hrt1 hpost (fun _ h => h.elim) (fun _ _ _ _ _ _ h => h) hreg,
    (fun c hc => by cases hc), fresh2_none (by rw [show c437.rs = rsS from rfl, rsS_eq]; decide), fun q hq => ?_, ?_,
    fun x hx => hx.elim (fun hx => .inl (covered_all (ex := exOf [(.rax, 79)] []) (gC_gok _ _ _ _ _)
      (by rw [List.append_nil]; exact e432.2.1) hx)) (fun hx => .inr (.inl hx)), ?_⟩
  · simp only [c437, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    show g' 30 = (c437.envAt k g' st2.data).base 7 + BitVec.ofInt 64 0
    rw [Env.base_eq (show (c437.regions g')[7]? = some (g' 30, 240) by rw [Cut.regions_get, show c437.rs = rsS from rfl, rsS_eq]; rfl)]
    simp
  · refine alignS_ok (m0 := m0) (Env.base_eq (show (c437.regions g')[0]? = some (g' 17, fsz + 72) by
      rw [Cut.regions_get, show c437.rs = rsS from rfl, rsS_eq]; rfl) |>.trans ?_) h.2.1 (by omega)
    rw [e' 17 (by decide)]
    exact base17 hA
  rcases hal.2 with ⟨h0', -⟩ | ⟨h0', hH, -, hl⟩
  · exact .inl (e79.trans h0')
  have hnbw : NewBlk σ0 m0 σ1 st2.data (g' 79) 384 := by
    rw [e79]
    refine ⟨hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1⟩⟩
    rcases (hH.2.2 i hi).1 with h1 | h1 | h1
    · exact hrt1.2.2 _ h1
    · exact .inr (unm_of_kept hk0 h1)
    · exact h1.elim
  have hdis : ∀ b ∈ σ.live, Apart b.1 b.2 (g' 79) 384 := by
    have := hrt2.2.1.1.2.1
    unfold LiveDisjoint at this
    rw [hl] at this
    intro b hb
    rw [e79]
    exact apart_flip ((List.pairwise_cons.mp this).1 b hb)
  have hL2 := (hL.rtCall h hSr hs1 (hm.kept_ro hA.wf) hrsp hpost (fun _ h => h.elim) hrt2 hlive hdf2).congr
    (le_refl _) fun i hi => e' i (by omega)
  refine .inr ⟨σ1, ⟨hL2, hpk2.s, by rw [e79, hl]; exact List.mem_cons_self, hnbw,
    ⟨by rw [e' 33 (by decide)]; exact hdis _ hL.2.2.2.2.2.2.2.2.1, fun l hl hne => by
      rw [e' _ (by omega)]; exact hdis _ ((hL.2.2.2.2.2.2.2.2.2.2 l hl).2.2.2.2.resolve_left hne).1⟩,
    hQ g g' (fun i hi => e' i (by omega)) hq, fun i hi => ?_⟩, ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  · have hi' : i < rcSize := (show ProverAsm.Statement.Keccak.rcBytes.length = rcSize from rfl) ▸ hi
    obtain ⟨hoff, hown, -⟩ := rc_region h
    have hmap : (m0.dmem.get? (rcAddr + BitVec.ofNat 64 i)).isSome := by rw [(pre_ps h).2.2 i hi]; rfl
    have hret := offStack_not_ret h hoff hi'
    refine (hpost.2.2.2.1 _ fun hc => ?_).trans ((hs1 _ hret).trans (hrc i hi))
    rcases hc with ho | hsc | hg | hu
    · exact entry_not_own hrt1 hmap (hown i hi') ho
    · exact hret (scratch_below h hSr hrsp hsc).1
    · exact hg
    · have := hk0 _ hmap; rw [Option.isNone_iff_eq_none.mp hu] at this; cases this
  · show FsAt st2.data.dmem (psOf m0) a.ps.sponge
    obtain ⟨B, hB, hat⟩ := (pre_ps h).1.1
    refine ⟨B, hB, fun i hi => ?_⟩
    have h240 := ProverAsm.Transcript.X64Tier.stateBytes_length hB
    rw [hpk2.2 _ (ps240_in (ProverAsm.Transcript.X64Tier.inRange_add _ (by omega))), hat i hi]

/-- **The samples from `check_bus_shape`** (432 to 776): `w`'s block, then seventeen draws, or a stop. -/
theorem samples_from432 (hp : Placed code k) {Sr : Nat} (hmal : MallocSpec rt Sr) (hD : DuplexSpec)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) (hSr : Sr + fsz ≤ S)
    (hDS : duplexStack + fsz ≤ S) {Q : (Nat → BitVec 64) → Prop}
    (hQ : ∀ g g' : Nat → BitVec 64, (∀ i < 78, g' i = g i) → Q g → Q g') {n : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c432 (P432 rt σ0 m0 a Q n) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g',
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) cB (PSm rt σ0 m0 a Q n 17) g' st') st :=
  Eventually.bind (malloc432 hp hmal h hS hSr hQ hA) fun _ ⟨_, hB⟩ => samples_step hp hD h hS hDS hQ hB

end

end

end ProverAsm.Bus.X64.Balance
