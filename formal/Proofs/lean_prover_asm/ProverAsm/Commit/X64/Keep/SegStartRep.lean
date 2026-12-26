module

public import ProverAsm.Commit.X64.Keep.SegStartIn
public import ProverAsm.Commit.X64.Keep.CompleteBand

/-!
# The segment after the claim

From right after the claim of its block (`ClaimB`) a sink call hashes the block (`absorb` to its call of `complete`),
climbs its group, and arrives at its unit with `complete`'s first `lock xadd`, one step from `FillB` or `DoneB`; or, a
tree of one block, climbs the whole level and returns (`RetDone`): `claimed_seg`.

At `complete`'s entry memory holds the block's hashed builder, which is the model's after its step from the claimed
block (`repMem_hashed`, `held_rep1`). Memory changed only on the call's stack and in the block's nodes of the cut
(`step0In_frame`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Semantics ProverAsm.Runtime
  ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle
  ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open ProverAsm.Statement.Keccak (hashManyStack leafHashStack)
open ProverAsm.Keccak.X64 (HashManySpecIn step0In_mono memcpy_specR)
open ProverAsm.Commit.X64.Finish (AtF length_digestBytes)
open ProverAsm.Commit.X64.Absorb (AbsorbPreW PXs Xa Xn claimedRd claimedWr site_digestBytes usizeAt_byte)

@[expose] public section

/-! ## The representation after the claimed block's step -/

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {first0 wt : Nat}
  {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {d0 : DataMem} {a : BitVec 64}

/-- **One step of a held task, against memory** (`held_rep2` for one step). -/
theorem held_rep1 (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hw0 : 0 < wt) (hw : wt ∣ first0)
    {c : Claim} (hc : c.stop ≤ wt) {t : Nat} (ht : t ∈ Ctx.claimBlocks first0 c) (hJ : ∀ q, Hdr p q → J q)
    (hHr : ∀ d d', (∀ q, Hdr p q → d'.get? q = d.get? q) → H d' = H d) {M M' : DataMem}
    {s : DataMem × (Claim → MLoc)} (h : sinkRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M s)
    {x : MerkleConf} (hR : Rep cx p base uptr N cut d0 Arena Free first0 s x) {pc : AbsorbPc} (hx : s.2 c t = some pc)
    (hM : RepMem base uptr N cut d0 M' (cx.advStep t x).1) (hk : Kept M M')
    (hout : ∀ q, JobByte J H M q → ¬ InBuilder base uptr N cut q → M'.get? q = M.get? q) :
    let f := liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t)
    sinkRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M' (f s) ∧
      Rep cx p base uptr N cut d0 Arena Free first0 (f s) (cx.advStep t x) ∧
      (f s).2 c t = some (memStep cx base uptr N cut pc s.1).2 ∧ ∀ t', t' ≠ t → (f s).2 c t' = s.2 c t' := by
  intro f
  have h1 : HoldOne s.2 := by obtain ⟨-, -, -, -, -, h1⟩ := h.1; exact h1
  obtain ⟨hR1, hx1, ho1, hb1⟩ := held_step (a := a) hL hR h1 hx
  exact ⟨sinkRep_own hL hJ hHr h (mq_step hL hfa hw0 hw hc ht h.1) hb1 (fun q hq ↦ hM.builder_eq hR1.1 hq) hk hout,
    hR1, hx1, ho1⟩

end

section
variable [Host] {uptr : Nat → BitVec 64} {d0 M : DataMem} {st0 : Builder}

/-- **Memory represents the builder that `complete` is called with**, from memory `M` that represents the builder `st0`
before: every node written before is written, and an unwritten node's slot is as in `M`. -/
theorem repMem_of_pre {c : Complete.Call} (hp : Complete.PreC c) (hups : ∀ j < c.ups.length, c.ups.getD j 0 = uptr j)
    (hR : RepMem c.np uptr c.N c.cut d0 M st0)
    (hgrow : ∀ j i, (st0.nodes j i).isSome → (c.st.nodes j i).isSome)
    (hsame : ∀ j i, InTree c.N c.cut j i → c.st.nodes j i = none → ∀ k < 32,
      c.m0.dmem.get? (nodeAddr c.np c.N c.cut j i + BitVec.ofNat 64 k) =
        M.get? (nodeAddr c.np c.N c.cut j i + BitVec.ofNat 64 k)) :
    RepMem c.np uptr c.N c.cut d0 c.m0.dmem c.st := by
  obtain ⟨-, hNA, hUA⟩ := (Complete.PreC.mem0 hp).1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlen, -, -⟩ := hp.b
  refine ⟨rfl, rfl, fun j i hin k hk ↦ ?_, fun j u hin k hk ↦ ?_⟩
  · cases hv : c.st.nodes j i with
    | none =>
      have hv0 : st0.nodes j i = none := by
        cases h0 : st0.nodes j i with
        | none => rfl
        | some v =>
          have := hgrow j i (by rw [h0]; rfl)
          rw [hv] at this; cases this
      have hr := hR.nodes_eq j i hin k hk
      rw [hv0] at hr
      exact (hsame j i hin hv k hk).trans hr
    | some v =>
      have hb := hNA j i v hin.1 hin.2.1 hin.2.2 hv
      rw [← c.nodeAddr_site hin.1]
      dsimp only
      rw [hb k (by rw [length_digestBytes]; exact hk), site_digestBytes v hk, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [length_digestBytes]; exact hk), Option.getD_some]
  · have hj : j < c.ups.length := by rw [hlen]; exact Nat.lt_succ_of_le hin.1
    unfold unitAddr
    rw [← hups j hj]
    exact usizeAt_byte (hUA j hj u hin.2) hk

end

/-! ## The segment -/

section
variable [Host] {rt : Runtime} {S : Nat} {sink : Sink} {j : SinkJob} {J : BitVec 64 → Prop}
  {H : DataMem → List (BitVec 64 × Nat)} {cx : Ctx} {p np up : BitVec 64} {uptr : Nat → BitVec 64}
  {N cut : Nat} {lh : LeafHasher} {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop}
  {first0 wt : Nat} {f : Nat} {xs : List K}

omit [Host] in
/-- The blocks' index is below the flags' count only when its flag is set, once its task is claimed. -/
theorem flagsDone_held {M : DataMem} {ls : Claim → MLoc} {d0 : DataMem} {x : MerkleConf}
    (hRM : Rep cx p np uptr N cut d0 Arena Free first0 (M, ls) x) (hon : OnceDone p M) (hfl : flagsLen p M = cx.G0)
    {t : Nat} (htG : t < cx.G0) (hns : ¬ AtStart (x.2 t)) : flagsDone p M t = true := by
  have hb := (hRM.2.2.2.1 hon).2.2 t (by rw [show flagsLen p (M, ls).1 = cx.G0 from hfl]; exact htG)
  unfold flagsDone
  refine (@decide_eq_true_iff _ (_)).mpr ⟨hon, by rw [hfl]; exact htG, ?_⟩
  unfold flagByte
  rw [show M.get? (flagsPtr p M + BitVec.ofNat 64 t) = OutFlags x.2 t from hb]
  unfold OutFlags
  rw [ite_eq_right hns]
  decide

/-- **`absorb`'s run from right after its claim to its call of `complete`**, confined to its own accesses, with memory
outside its writes unchanged: `Absorb.cXs_stepR` and `Absorb.cS_intoR` at the runtime `noRt`. -/
theorem into_complete {ka : Nat} (hpa : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka) {σ : RtState}
    {B : Builder} {ups : List (BitVec 64)} {fl : BitVec 64 × Nat} {dn : Nat → Bool} {m2 : MachineData}
    (hpre : AbsorbPreW rt S 4 σ B np up ups (some fl) dn f xs m2) (hC : Absorb.HashedOk B f xs) (hS : Absorb.fsz ≤ S)
    {Sl Sh Sm Sc : Nat} (hleaf : rt.budget ≤ Sl ∧ LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ S)
    (hhm : rt.budget ≤ Sh ∧ HashManySpecIn Sh) (hSh : hashManyStack Sh + Absorb.fsz ≤ S) (hSm : rt.budget ≤ Sm ∧ Sm + Absorb.fsz ≤ S)
    (hSc : Sc + Absorb.fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF ka m2 Absorb.fsz σ S (Xa m2 B np up ups (some fl)) Absorb.cXs
      (PXs rt S σ m2 (Xa m2 B np up ups (some fl)) (Xn m2 B np up ups) B (some fl) dn f xs) g st)
    (hnd : dn (f >>> (g 25).toNat) = false) {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, claimedRd S m2 B np f xs q → Rd q)
    (hWr : ∀ q, claimedWr S m2 B np f xs q → Wr q) :
    Eventually (step0In Host.exe rt Rd Wr) (fun s ↦ AtStop s ∨
      ((∃ K, Absorb.IntoComplete Sc 4 (Absorb.CompleteArgs m2 B np up ups (some fl) f xs) K
        (Absorb.BackW ka m2 σ S (Xa m2 B np up ups (some fl))) s) ∧
        SameOutside st.data.dmem s.data.dmem (claimedWr S m2 B np f xs))) st := by
  let tr := step0In Host.exe (noRt rt.budget) (claimedRd S m2 B np f xs) (claimedWr S m2 B np f xs)
  have hlift : Absorb.LiftC S m2 B np f xs tr := fun _ _ h ↦ .inl (step1Acc_iff.mp h)
  have hleafR : Absorb.LeafR S m2 B np f xs tr Sl := fun m ⟨hm, h1, h2⟩ ↦
    (hleaf.2 (noRt rt.budget) hleaf.1 m hm).of_imp fun _ _ h ↦ step0In_mono h1 h2 h
  have hrun : Eventually tr (fun s ↦ AtStop s ∨
      ∃ K, Absorb.IntoComplete Sc 4 (Absorb.CompleteArgs m2 B np up ups (some fl) f xs) K
        (Absorb.BackW ka m2 σ S (Xa m2 B np up ups (some fl))) s) st :=
    (Absorb.cXs_stepR hlift hpa hpre hS hA hnd).bindR fun s ⟨g', hA'⟩ ↦
      (Absorb.cS_intoR hlift hpa hpre hC hS hleafR hSl (fun m hm ↦ hhm.2.specR (rt := noRt rt.budget) hhm.1 m hm) hSh
        (fun m hm ↦ memcpy_specR (rt := noRt rt.budget) hSm.1 m hm) hSm.2 hSc hA').monoR fun _ h ↦ h.imp_right fun h ↦ ⟨_, h⟩
  refine ((frameR step0In_frame hrun).monoR fun s ⟨h, hs⟩ ↦ h.imp_right fun h ↦ ⟨h, hs⟩).of_imp fun _ _ h ↦ ?_
  exact step0In_noRt rt (step0In_mono hRd hWr h)

omit [Host] in
/-- **The ghosts of the claimed block are the model's**: its index, the flags' count and its rows, from the ghosts'
facts of a builder with the tree's leaves. -/
theorem block_ghosts {B : Builder} {g : Nat → BitVec 64} {t : Nat} (hsh : Absorb.Shape B xs g)
    (hbl : Absorb.Block B f g) (hrl : (rowsOf B.leaves.rowBytes xs).length = 2 ^ cx.sh.b)
    (hBN : B.numLeaves = 2 ^ cx.sh.h) (hf : f = t * 2 ^ cx.sh.b) :
    f >>> (g 25).toNat = t ∧ cx.G0 = (g 24).toNat ∧ Absorb.blockRows B xs = 2 ^ cx.sh.b := by
  have h20 : 2 ^ cx.sh.b = (g 20).toNat := hrl.symm.trans (Absorb.rows_length hsh)
  have h25 : (g 25).toNat = cx.sh.b :=
    (Nat.pow_right_injective (Nat.le_refl 2) (h20.trans hbl.1)).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [h25, hf, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  · rw [hbl.2.2.2.2, h25, hBN, Nat.shiftRight_eq_div_pow, Nat.pow_div cx.sh.b_le_h (by decide)]
    unfold Ctx.G0
    exact rfl
  · rw [h20, hsh.2.2.1]

/-- **`absorb`'s weak return is one of the first entry's**: from its call made again at memory `d` with the flag byte
`fb` clear (`hpre2`), a byte of the builder's buffers (`hxa`), to the call entered at `m1`, whose return address, builder
but its `OnceLock` and `memcpy` slot `d` keeps (`hret`, `hbld`, `hgot`). -/
theorem backW_remade {ka lanes lanes' : Nat} {σA σ : RtState} {st0 B : Builder} {np' up' np up : BitVec 64}
    {ups' ups : List (BitVec 64)} {fp fp' : Option (BitVec 64 × Nat)} {dn dn' : Nat → Bool} {f' : Nat} {xs' : List K}
    {m1 : MachineData} {d : DataMem} {fb : BitVec 64}
    (hpre0 : AbsorbPreW rt S lanes σA st0 np' up' ups' fp dn' f' xs' m1)
    (hpre2 : AbsorbPreW rt S lanes' σ B np up ups fp' dn f xs { m1 with dmem := unflag d fb }) (hS : Absorb.fsz ≤ S)
    (hk : Kept m1.dmem d) (hxa : Xa { m1 with dmem := unflag d fb } B np up ups fp' fb)
    (hret : ∀ k < 8, d.get? (rspOf m1 + BitVec.ofNat 64 k) = m1.dmem.get? (rspOf m1 + BitVec.ofNat 64 k))
    (hbld : ∀ q, InRange (reg m1 .rdi) 328 q → ¬ Absorb.OnceB (reg m1 .rdi) q → d.get? q = m1.dmem.get? q)
    (hgot : ∀ q, InRange (gotAddr "memcpy") 8 q → d.get? q = m1.dmem.get? q) {X2 : BitVec 64 → Prop}
    {d' : MachineData} {s2 : MachineState}
    (h : Absorb.BackW ka { m1 with dmem := unflag d fb } σ S X2 d' s2) :
    Absorb.BackW ka m1 σA S (Xa m1 st0 np' up' ups' fp) d' s2 := by
  have h1 : ∀ k < 8, rspOf m1 + BitVec.ofNat 64 k ≠ fb := fun k hk e ↦
    Absorb.xa_off hpre2 hxa (by rw [← e]; exact ret_on_stack _ S hk)
  have h2 : ∀ q, InRange (reg m1 .rdi) 328 q → q ≠ fb := fun q hq e ↦ by
    have h' := (Absorb.p_mine hpre2 (i := (q - reg m1 .rdi).toNat) hq).2.2.2
    rw [show reg { m1 with dmem := unflag d fb } .rdi + BitVec.ofNat 64 (q - reg m1 .rdi).toNat = q from
      (eq_add_of_inRange hq).symm, e] at h'
    exact h' hxa
  have h3 : ∀ q, InRange (gotAddr "memcpy") 8 q → q ≠ fb := fun q hq e ↦ by
    have h' := (Absorb.got_mine hpre2 (l := "memcpy") (by decide) hq).2.2.2
    rw [← eq_add_of_inRange hq, e] at h'
    exact h' hxa
  exact backW_anchor hpre0 hS (fun q hq ↦ kept_unflag _ _ q (hk q hq))
    (fun k hk ↦ (unflag_ne _ (h1 k hk)).trans (hret k hk))
    (fun q hq ho ↦ (unflag_ne _ (h2 q hq)).trans (hbld q hq ho))
    (fun q hq ↦ (unflag_ne _ (h3 q hq)).trans (hgot q hq)) h

omit [Host] in
/-- Two moves of memory are one. -/
theorem Moved.trans {m0 : MachineData} {M M' M'' : DataMem} (h : Moved S np uptr N cut m0 M M')
    (h' : Moved S np uptr N cut m0 M' M'') : Moved S np uptr N cut m0 M M'' :=
  ⟨fun q hq ↦ h'.1 q (h.1 q hq), fun q hq ↦ (h'.2 q hq).trans (h.2 q hq)⟩

/-- **`absorb`'s regions are off its callee's scratch stack**, the callee entered from the base of `absorb`'s frame. -/
theorem prot_off_callee {lanes : Nat} {σ : RtState} {B : Builder} {ups : List (BitVec 64)}
    {fp : Option (BitVec 64 × Nat)} {dn : Nat → Bool} {m1 d : MachineData}
    (hpre : AbsorbPreW rt S lanes σ B np up ups fp dn f xs m1) {Sc : Nat} (hSc : Sc + Absorb.fsz ≤ S)
    (hd : rspOf d = rspOf m1 - BitVec.ofNat 64 Absorb.fsz) {a : BitVec 64} (ha : Absorb.absorbProtW m1 a) :
    ¬ scratch d Sc a := by
  intro hs
  have hrt := Absorb.apre_rt hpre
  have h1 := (Finish.callee_stack hrt hSc hd (Finish.scratch_ret hs)).1
  rcases ha with ha | ⟨ha, -⟩ | ha
  · obtain ⟨hS0, hS1⟩ := Finish.stack_facts hrt
    have hf := toNat_sub_ofNat (x := rspOf m1) (n := Absorb.fsz) (by omega)
    have hc : (rspOf d - BitVec.ofNat 64 Sc).toNat = (rspOf m1).toNat - Absorb.fsz - Sc := by
      rw [hd, toNat_sub_ofNat (by omega), hf]
    unfold scratch at hs
    rw [inRange_iff (by rw [hc]; omega), hc] at hs
    rw [inRange_iff (by rw [hf]; omega), hf] at ha
    omega
  · rw [eq_add_of_inRange ha] at h1
    exact (Absorb.p_mine hpre ha).2.2.1 h1
  · rw [eq_add_of_inRange ha] at h1
    exact (Absorb.got_mine hpre (l := "memcpy") (by decide) ha).2.2.1 h1

/-- **A byte of the nodes of a call's group at the cut's level** is a byte of one of them. -/
theorem group_nodes {c : Complete.Call} (hp : Complete.Pre c) (hlv : c.level = c.cut) {q : BitVec 64}
    (hq : InRange (c.np + BitVec.ofNat 64 (32 * c.first)) (32 * c.n) q) :
    ∃ i, c.first ≤ i ∧ i < c.first + c.n ∧ InTree c.N c.cut c.cut i ∧
      InRange (nodeAddr c.np c.N c.cut c.cut i) 32 q := by
  obtain ⟨h, hN, -, -, -⟩ := hp.toPreC.shape
  obtain ⟨hLe, -, -⟩ := hp.level_le
  have hLh : c.cut ≤ h := by rw [hlv, hN, Nat.log2_two_pow] at hLe; exact hLe
  have hrsN : (c.np, 32 * c.len) ∈ c.rs := by rw [Complete.Call.rs_eq]; simp
  have hin : c.first + c.n ≤ 2 ^ (h - c.cut) := by
    have h1 : c.first + c.n ≤ c.N >>> c.level := hp.inside
    rwa [hlv, shiftRight_two_pow hN hLh] at h1
  obtain ⟨⟨j, i⟩, hm, hT, hR⟩ := nodes_node hN (hp.toPreC.offStack hrsN).1 (Nat.le_refl _) hLh hin (q := q) (by
    rw [c.nodeAddr_site (Nat.le_refl _)]
    unfold nodeAddr
    rw [Nat.sub_self, Nat.zero_add]
    exact hq)
  obtain ⟨rfl, h2, h3⟩ := mem_levelNodes.mp hm
  exact ⟨i, h2, h3, hT, hR⟩

/-- **The segment after the claim**: from `ClaimB`, the block's task `first0 + i` held `claimed`, the machine runs,
within `Rd` and `Wr`, to a stop, the sink call's return (`RetDone`), or `complete`'s first `lock xadd` (an atomic
access to a counter among `Lw`), one step from `FillB` or `DoneB` at the boundary `1` of the rounds, of the model's
state after the task's next three steps. The job's facts are `fill_seg`'s; the block's rows are the model's (`hrows`),
from leaf `f` (`hf`); the callees are within their confined contracts. `Rd` and `Wr` hold the call's stack, the
builder's own memory, the rows and `memset`'s GOT slot, the block's nodes of the cut (`hBand`) and its group's climb
(`hRdG`, `hWrG`). -/
theorem claimed_seg {sb : List UInt8} {ups : List (BitVec 64)} {a : BitVec 64}
    (hL : Layout p np uptr N cut Arena Free) (hFb : ∀ q, InBuilder np uptr N cut q → ¬ Free q)
    (hJh : ∀ q, Hdr p q ∨ InBuilder np uptr N cut q ∨ MerkleRead p up N tabs q → J q)
    (hJo : ∀ q, InRange p mbBytes q ∨ MerkleOwn p np up uptr N cut (absorbTabs sb) q → J q)
    (hH : ∀ d, OnceDone p d → (flagsPtr p d, flagsLen p d) ∈ H d)
    (hHr : ∀ d d', (∀ q, Hdr p q → d'.get? q = d.get? q) → H d' = H d)
    (htabs : ∀ d, MerkleInv p np up uptr N cut lh tabs Arena Free d →
      MerkleInv p np up uptr N cut lh (absorbTabs sb) Arena Free d) (hsb : sb.length = 8)
    (hvt : ∀ d, BytesAt d claimOnceSlot.1 sb → ClaimOnceVtableAt d)
    (halign : ∀ t ∈ absorbTables, (Kraken.label! t.1).toBitVec.toNat % ProverAsm.Statement.tableAlign t.1 = 0)
    (hlen : ups.length = Nat.log2 N + 1) (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j])
    (hNB : 32 * ((2 * N) >>> cut - 1) < 2 ^ 63) (hlh : cx.lh = lh) (hleaf : LeafOk lh)
    (hπ : cx.π = keccakF1600) (hlanes : cx.sh.lanes = 4)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hw0 : 0 < wt) (hw : wt ∣ first0)
    {c : Claim} (hcw : c.stop ≤ wt) {i : Nat} (ht : first0 + i ∈ Ctx.claimBlocks first0 c)
    (htG : first0 + i < cx.G0) (hfirst : f ≤ N) (hxs : 0 < xs.length) (hxs63 : 8 * xs.length < 2 ^ 63)
    (hf : f = (first0 + i) * 2 ^ cx.sh.b) (hrows : cx.rows (first0 + i) = rowsOf lh.rowBytes xs)
    {kq : Nat} (hpq : Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq) {Sl Sh Sm Sc S0 : Nat}
    (hleafS : rt.budget ≤ Sl ∧ LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ S)
    (hhm : rt.budget ≤ Sh ∧ HashManySpecIn Sh) (hSh : hashManyStack Sh + Absorb.fsz ≤ S) (hSm : rt.budget ≤ Sm ∧ Sm + Absorb.fsz ≤ S)
    (hSc : Sc + Absorb.fsz ≤ S) (hHM : rt.budget ≤ S0 ∧ HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    {m0 : MachineData} (hp0 : word m0.dmem (reg m0 .rdi) = p)
    (henv : ∀ M s, sinkRep cx p np up uptr N cut lh tabs Arena Free first0 wt J H M s → word M (reg m0 .rdi) = p)
    {Lw : DataMem → List (BitVec 64 × Nat)} (hLw : ∀ d j u, InUnits N j u → (unitAddr uptr j u, 8) ∈ Lw d)
    {Rd Wr Rd' Wr' : BitVec 64 → Prop}
    (hRd : ∀ q, scratchRet m0 S q ∨ InRange p 328 q ∨ InRange up (16 * ups.length) q ∨
      (∃ t ∈ ProverAsm.Statement.tableRegions absorbTables, InRange t.1 t.2 q) ∨ InRange (gotAddr "memcpy") 8 q →
      Rd q ∧ Rd' q)
    (hRdA : ∀ q, InRange (reg m0 .rdx) (8 * xs.length) q ∨ InRange (gotAddr "memset") 8 q → Rd q)
    (hWr : ∀ q, scratchRet m0 S q → Wr q ∧ Wr' q)
    (hBand : ∀ q, InRange (np + BitVec.ofNat 64 (32 * (f >>> cut)))
      (32 * ((cx.rows (first0 + i)).length >>> cut)) q → Rd q ∧ Wr q)
    {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (hRdG : ∀ (c' : Complete.Call), c'.np = np → c'.N = N → c'.cut = cut → ∀ q,
      Complete.climbBand c' cut (f >>> cut) ((cx.rows (first0 + i)).length >>> cut) q ∨
        InRange (c'.nodeAddr cut (c'.climbOf cut (f >>> cut) ((cx.rows (first0 + i)).length >>> cut)).1)
          (32 * ((cx.rows (first0 + i)).length >>> cut)) q → Rd q)
    (hWrG : ∀ (c' : Complete.Call), c'.np = np → c'.N = N → c'.cut = cut → ∀ q,
      Complete.climbBand c' cut (f >>> cut) ((cx.rows (first0 + i)).length >>> cut) q → Wr q)
    (h : ClaimB rt S sink J H j f xs (sinkRep cx p np up uptr N cut lh tabs Arena Free first0 wt J H) cx N cut lh c
      (first0 + i) m0 st s) :
    let g := cstep cx p np uptr N cut Arena (fun _ ↦ a) c (first0 + i)
    Eventually (SegStepIn Host.exe rt Rd Wr) (fun st₁ ↦ AtStop st₁ ∨
      (AtomicAt Host.exe (Lw st₁.data.dmem) st₁ ∧ step1 Host.exe st₁ (fun st₂ ↦
        (FillB rt S sink J H j f xs (sinkRep cx p np up uptr N cut lh tabs Arena Free first0 wt J H) N cut c
          (first0 + i) 1 m0 st₂ (runSteps ([g, g, g].map (liftStep c)) s) ∨
        DoneB rt S sink J H j f xs (sinkRep cx p np up uptr N cut lh tabs Arena Free first0 wt J H) Rd' Wr' c
          (first0 + i) m0 st₂ (runSteps ([g, g, g].map (liftStep c)) s)) ∧
          Moved S np uptr N cut m0 st.data.dmem st₂.data.dmem)) ∨
      (RetDone rt H (sinkRep cx p np up uptr N cut lh tabs Arena Free first0 wt J H) first0 c i m0 st₁
        (runSteps ([g, g, g].map (liftStep c)) s) ∧
        CallF rt S sink J H j f xs m0 st₁.data.dmem ∧ Moved S np uptr N cut m0 st.data.dmem st₁.data.dmem)) st := by
  intro g₀
  obtain ⟨⟨σ₀, hcall, hfresh⟩, hrep, hlater, hQ, ⟨hrun, hkeep⟩⟩ := h
  obtain ⟨m1, ka, lanes, σA, st0, np', up', ups', fp, done0, first', xs', Out, Hc, g, hpa, ht1, hpre0, hS, hA, h48, B,
    hBN, hBc, hBl, hsh, hbl, h27⟩ := hrun
  have hups : ∀ j' < ups.length, ups.getD j' 0 = uptr j' := fun j' hj ↦ by rw [huptr j' hj]; simp [hj]
  -- the model at the claimed block
  obtain ⟨d0, x, hR0, -, h1⟩ := hrep.1.2
  obtain ⟨hon, hfl, hRM, hpre⟩ := apreW_held hL hFb hJh hJo hH hHr htabs hsb hvt halign hlen huptr hNB hlh hleaf hlanes
    htG hfirst hxs hxs63 hp0 (henv _ _ hrep) ht1 hcall hrep hR0 hQ
  obtain ⟨B0, Cc, Bb, φ, hrunM⟩ := id hR0.2.2.2.2.2
  obtain ⟨-, hx0, hns⟩ := hR0.2.2.2.2.1.1 c _ _ hQ
  have hN : x.1.numLeaves = N := hR0.1.numLeaves_eq
  have hcut : x.1.cut = cut := hR0.1.cut_eq
  have hlv : x.1.leaves = lh := hrunM.inv.leaves.trans hlh
  have hrl : (rowsOf lh.rowBytes xs).length = 2 ^ cx.sh.b := by rw [← hrows]; exact cx.rows_len _
  have hx1 : x.2 (first0 + i) = .claimed f (rowsOf x.1.leaves.rowBytes xs) := by rw [hx0, hf, hrows, hlv]
  -- the ghosts' facts, of the model's builder
  have hsh' : Absorb.Shape x.1 xs g := by unfold Absorb.Shape at hsh ⊢; rw [hlv, hcut, ← hBl, ← hBc]; exact hsh
  have hbl' : Absorb.Block x.1 f g := by unfold Absorb.Block at hbl ⊢; rw [hN, ← hBN]; exact hbl
  obtain ⟨hidx, hG, hbr0⟩ := block_ghosts (cx := cx) hsh' hbl' (by rw [hlv]; exact hrl) hrunM.inv.numLeaves hf
  have h24 : flagsLen p st.data.dmem = (g 24).toNat := hfl.trans hG
  have hdn : flagsDone p st.data.dmem (f >>> (g 25).toNat) = true := by
    rw [hidx]; exact flagsDone_held hRM hon hfl htG (by rw [hx0]; exact hns)
  -- `absorb`'s call made again, the block's flag clear
  have hd1 : m1.dmem = m0.dmem := ht1.1
  have hrsp1 : rspOf m1 = rspOf m0 := Sink.rspOf_tail ht1
  have hpp : reg m1 .rdi = p := by rw [ht1.2.2.1, hp0]
  have htl : ∀ q, scratchRet m1 S q ↔ scratchRet m0 S q := fun q ↦ by unfold scratchRet; rw [hrsp1]
  have hretM : word st.data.dmem (rspOf m1) = g 16 := by
    refine Eq.trans ?_ hA.fixed.ret.symm
    unfold word
    rw [loadInt_congr fun k hk ↦ ?_]
    rw [hd1, hrsp1]
    exact hkeep _ (.inl (Runtime.inRange_add hk))
  obtain ⟨hi, hpre2, hA2⟩ := claim_remake hpre hS hA hretM h48 hsh' hbl' h27 h24 hdn
  generalize hfb : off (flagsPtr p st.data.dmem) (f >>> (g 25).toNat) = fb at hpre2 hA2
  have hxa : Xa { m1 with dmem := unflag st.data.dmem fb } x.1 np up ups
      (some (flagsPtr p st.data.dmem, flagsLen p st.data.dmem)) fb := by
    rw [← hfb]; exact flag_xa (fl := (flagsPtr p st.data.dmem, flagsLen p st.data.dmem)) hi
  have hC : Absorb.HashedOk x.1 f xs := hashedOk_of_run hrunM hπ hx1
  -- `absorb`'s accesses are within the sets
  have hbr : Absorb.blockRows x.1 xs = (cx.rows (first0 + i)).length := hbr0.trans (cx.rows_len _).symm
  have hWrA : ∀ q, claimedWr S { m1 with dmem := unflag st.data.dmem fb } x.1 np f xs q → Wr q := fun q hq ↦ by
    rcases hq with hq | hq
    · exact (hWr q ((htl q).mp hq)).1
    · refine (hBand q ?_).2
      have hq' : InRange (np + BitVec.ofNat 64 (32 * (f >>> x.1.cut)))
        (32 * (Absorb.blockRows x.1 xs >>> x.1.cut)) q := hq
      rwa [hcut, hbr] at hq'
  have hRdA' : ∀ q, claimedRd S { m1 with dmem := unflag st.data.dmem fb } x.1 np f xs q → Rd q := fun q hq ↦ by
    rcases hq with (hq | hq) | hq | hq | hq | ⟨l, hl, hq⟩
    · exact (hRd q (.inl ((htl q).mp hq))).1
    · refine (hBand q ?_).1
      have hq' : InRange (np + BitVec.ofNat 64 (32 * (f >>> x.1.cut)))
        (32 * (Absorb.blockRows x.1 xs >>> x.1.cut)) q := hq
      rwa [hcut, hbr] at hq'
    · refine (hRd q (.inr (.inl ?_))).1
      have hq' : InRange (reg m1 .rdi) 328 q := hq
      rwa [hpp] at hq'
    · refine hRdA q (.inl ?_)
      have hq' : InRange (reg m1 .rdx) (8 * xs.length) q := hq
      rwa [ht1.2.2.2 .rdx (by decide)] at hq'
    · exact (hRd q (.inr (.inr (.inr (.inl hq))))).1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact (hRd q (.inr (.inr (.inr (.inr hq))))).1
      · exact hRdA q (.inr hq)
  refine ((into_complete (rt := rt) (Sm := Sm) hpa hpre2 hC hS hleafS hSl hhm hSh hSm hSc hA2 (by simp) hRdA'
    hWrA).of_imp fun _ _ h ↦ Or.inl h).bindR fun ⟨m, pc⟩ hs ↦ ?_
  rcases hs with hs | ⟨⟨K, hpc, ⟨st1, np1, up1, ups1, fp1, L, F, n, hP, hArgs, -⟩, hKw⟩, hframe⟩
  · exact .done _ (.inl hs)
  simp only at hpc hframe hKw hArgs hP
  obtain ⟨e1, e2, e3, e4, hfp, e5, e6, e7, hrsp, hrdi, hk2⟩ := hArgs
  have hrn : (rowsOf x.1.leaves.rowBytes xs).length = (cx.rows (first0 + i)).length := by rw [hlv, hrows]
  rw [hcut] at e5 e6 e7
  rw [hrn] at e7
  have e8 := hfp _ rfl
  subst st1 np1 up1 ups1 fp1 L F n
  replace hrsp : rspOf m = rspOf m1 - BitVec.ofNat 64 Absorb.fsz := hrsp
  replace hrdi : reg m .rdi = reg m1 .rdi := hrdi
  have hkM : Kept st.data.dmem m.dmem := fun q hq ↦ hk2 q (kept_unflag _ _ q hq)
  -- the model's step: the block's hashed builder, the task at its group
  have hadv : cx.advStep (first0 + i) x = (Absorb.hashedSt x.1 f xs, upd x.2 (first0 + i)
      (.node 64 cut (f >>> cut) ((cx.rows (first0 + i)).length >>> cut))) := by
    unfold Ctx.advStep
    rw [hx1, hπ, absorbStep_claimed, hcut, hrn]
  obtain ⟨B', φ', hrun'⟩ := hrunM.step (first0 + i)
  rw [hadv] at hrun'
  have hhN : (Absorb.hashedSt x.1 f xs).numLeaves = N :=
    hrun'.inv.numLeaves.trans (hrunM.inv.numLeaves.symm.trans hN)
  have hhc : (Absorb.hashedSt x.1 f xs).cut = cut := hrun'.inv.cut.trans (hrunM.inv.cut.symm.trans hcut)
  -- `complete`'s call
  let C : Complete.Call := ⟨Sc, S0, m, Absorb.hashedSt x.1 f xs, np, up, ups,
    some (flagsPtr p st.data.dmem, flagsLen p st.data.dmem), cut, f >>> cut,
    (cx.rows (first0 + i)).length >>> cut, (· = Absorb.hashedSt x.1 f xs)⟩
  have hp : Complete.Pre C := Complete.Pre.of hP hS0 rfl
  have hCN : C.N = N := hhN
  have hCc : C.cut = cut := hhc
  obtain ⟨-, -, -, -, -, -, -, hsJ, -, -, -, -, -, -, -, hHS⟩ := id hcall
  have hJB : ∀ q, InBuilder np uptr N cut q → J q := fun q hq ↦ hJh q (.inr (.inl hq))
  -- the block's nodes of the cut
  have hbn : ∀ q, Absorb.bandAt x.1 np f xs q → ∃ i', f >>> cut ≤ i' ∧
      i' < f >>> cut + (cx.rows (first0 + i)).length >>> cut ∧ InTree N cut cut i' ∧
      InRange (nodeAddr np N cut cut i') 32 q := fun q hq ↦ by
    have hq' : InRange (np + BitVec.ofNat 64 (32 * (f >>> x.1.cut)))
        (32 * (Absorb.blockRows x.1 xs >>> x.1.cut)) q := hq
    rw [hcut, hbr] at hq'
    obtain ⟨i', h1, h2, h3, h4⟩ := group_nodes hp hhc.symm hq'
    rw [hCN, hCc] at h3 h4
    exact ⟨i', h1, h2, h3, h4⟩
  have hout1 : ∀ q, ¬ scratchRet m0 S q → ¬ InBuilder np uptr N cut q → m.dmem.get? q = st.data.dmem.get? q :=
    fun q h1 h2 ↦ hframe q fun hq ↦ hq.elim (fun h ↦ h1 ((htl q).mp h)) fun h ↦ by
      obtain ⟨i', -, -, h3, h4⟩ := hbn q h
      exact h2 (.inl ⟨cut, i', h3, h4⟩)
  have hmv : Moved S np uptr N cut m0 st.data.dmem m.dmem :=
    ⟨hkM, fun q hq ↦ hout1 q (fun h ↦ hq (.inl h)) fun h ↦ hq (.inr h)⟩
  -- memory there holds the hashed builder
  have hRM1 : RepMem np uptr N cut d0 m.dmem (Absorb.hashedSt x.1 f xs) := by
    have hg := grows_hashedSt (st := x.1) (first := f) (xs := xs) (c := cx.sh.b) (by rw [hlv]; exact hrl)
      (by rw [hf]; exact Nat.dvd_mul_left _ _) (by rw [hrunM.inv.cut]; exact cx.sh.c_le_b) (Absorb.apre_flags hpre).1
    have h0 : RepMem np uptr C.N C.cut d0 st.data.dmem x.1 := by
      rw [hCN, hCc]; exact repMem_here hL hFb hJB hrep hR0
    have h' := repMem_of_pre (c := C) hp.toPreC hups h0 hg fun j' i' hin hv k hk ↦ by
      rw [hCN, hCc] at hin ⊢
      have hqb : InBuilder np uptr N cut (nodeAddr np N cut j' i' + BitVec.ofNat 64 k) :=
        .inl ⟨j', i', hin, Runtime.inRange_add hk⟩
      refine hframe _ fun hq ↦ hq.elim (fun h ↦ hsJ _ ((htl _).mp h) (hJB _ hqb)) fun h ↦ ?_
      obtain ⟨i2, h1, h2, h3, h4⟩ := hbn _ h
      obtain ⟨hh, hNh, -, -, -⟩ := hp.toPreC.shape
      have hrsN : (C.np, 32 * C.len) ∈ C.rs := by rw [Complete.Call.rs_eq]; simp
      obtain ⟨rfl, rfl⟩ := site_inj (c := C) hNh (hp.toPreC.offStack hrsN).1 (by rw [hCN, hCc]; exact hin)
        (by rw [hCN, hCc]; exact h3) (q := nodeAddr np N cut j' i' + BitVec.ofNat 64 k)
        (by rw [hCN, hCc]; exact Runtime.inRange_add hk) (by rw [hCN, hCc]; exact h4)
      have hok := hp.fits
      rw [CompleteOk] at hok
      have h5 := hok.1 i' h1 h2
      have hv' : (Absorb.hashedSt x.1 f xs).nodes j' i' = none := hv
      rw [show C.st.nodes C.level i' = none from hv'] at h5
      cases h5
    rw [hCN, hCc] at h'
    exact h'
  obtain ⟨hrep1, hR1, hloc, hoth⟩ := held_rep1 (a := a) hL hfa hw0 hw hcw ht (fun q hq ↦ hJh q (.inl hq)) hHr hrep hR0
    hQ (by rw [hadv]; exact hRM1) hkM fun q hq hb ↦ hout1 q (fun hs ↦ by
      rcases hq with hq | ⟨bb, hbb, hin⟩
      · exact hsJ q hs hq
      · exact hHS bb hbb q hin hs) hb
  have hQ1 : (liftStep c g₀ s).2 c (first0 + i) =
      some (.node (63 + 1) cut (f >>> cut) ((cx.rows (first0 + i)).length >>> cut)) := by
    obtain ⟨-, hxq, -⟩ := hR1.2.2.2.2.1.1 c _ _ hloc
    refine hloc.trans ?_
    rw [← hxq, hadv]
    exact congrArg some (ite_eq_left rfl)
  rw [hadv] at hR1
  have hlater1 : ∀ t', first0 + i < t' → (liftStep c g₀ s).2 c t' = none := fun t' h ↦
    (hoth t' (Nat.ne_of_gt h)).trans (hlater t' h)
  -- the preconditions there
  obtain ⟨σ₁, hcall1, hfresh1⟩ : CallF rt S sink J H j f xs m0 m.dmem :=
    callF_own hL (fun q h ↦ hJh q (h.elim .inl (.inr ∘ .inl))) hHr hcall hfresh hkM hout1
  obtain ⟨-, -, -, hpre1⟩ := apreW_held hL hFb hJh hJo hH hHr htabs hsb hvt halign hlen huptr hNB hlh hleaf hlanes
    htG hfirst hxs hxs63 hp0 (henv _ _ hrep1) ht1 hcall1 hrep1 hR1 hQ1
  have hhdr : ∀ q, Hdr p q → m.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    hout1 q (fun hs ↦ hsJ q hs (hJh q (.inl hq))) fun hb ↦ by
      obtain ⟨k, hk, rfl⟩ := hq; exact (hL.hdr k hk).1 hb
  have hfp1 : flagsPtr p m.dmem = flagsPtr p st.data.dmem := by
    unfold flagsPtr
    rw [wordOf_congr fun k hk ↦ hhdr _ ⟨mbFlagsPtr + k, by unfold mbFlagsPtr mbBytes; omega, add_ofNat_add _ _ _⟩]
  have hfl1 : flagsLen p m.dmem = flagsLen p st.data.dmem := by
    unfold flagsLen
    rw [wordOf_congr fun k hk ↦ hhdr _ ⟨mbFlagsLen + k, by unfold mbFlagsLen mbBytes; omega, add_ofNat_add _ _ _⟩]
  rw [hfp1, hfl1] at hpre1
  -- `absorb`'s weak return, back at the first entry
  have hKw' : ∀ s2 : MachineState, s2.pc = retOf C.m0 → rspOf s2.data = rspOf C.m0 + 8#64 →
      Absorb.BackW ka m1 σA S (Xa m1 st0 np' up' ups' fp) C.m0 s2 := fun s2 h1 h2 ↦
    backW_remade hpre0 hpre2 hS hA.kept hxa (fun k hk ↦ by
      rw [hd1, hrsp1]; exact hkeep _ (.inl (Runtime.inRange_add hk))) (fun q hq ho ↦ by
      rw [hpp] at hq ho; rw [hd1]; exact hkeep _ (.inr (.inl (by rw [hp0]; exact ⟨hq, ho⟩)))) (fun q hq ↦ by
      rw [hd1]; exact hkeep _ (.inr (.inr hq))) (hKw s2 h1 h2)
  have hprotS : ∀ a, Absorb.absorbProtW m1 a → ¬ scratch C.m0 C.S a := fun a ha ↦
    prot_off_callee hpre0 hSc hrsp ha
  have hsc : ∀ q, scratchRet C.m0 C.S q → scratchRet m0 S q := fun q h ↦
    (htl q).mp (Finish.callee_stack (Absorb.apre_rt hpre0) hSc hrsp h).1
  -- `complete`'s accesses are within the sets
  have hRdC : ∀ q, Complete.completeRdG C cut (f >>> cut) ((cx.rows (first0 + i)).length >>> cut) q → Rd q := by
    rintro q ((h | h | h | h | h) | h)
    · exact (hRd q (.inl (hsc q h))).1
    · refine (hRd q (.inr (.inl ?_))).1
      have h' : InRange (reg m .rdi) 328 q := h
      rwa [hrdi, hpp] at h'
    · exact (hRd q (.inr (.inr (.inl h)))).1
    · exact (hRd q (.inr (.inr (.inr (.inl h))))).1
    · exact (hRd q (.inr (.inr (.inr (.inr h))))).1
    · exact hRdG C rfl hCN hCc q h
  have hWrC : ∀ q, Complete.completeWrG C cut (f >>> cut) ((cx.rows (first0 + i)).length >>> cut) q → Wr q := by
    rintro q (h | h)
    · exact (hWr q (hsc q h)).1
    · exact hWrG C rfl hCN hCc q h
  have hliftC : Complete.Lift C (step0In Host.exe rt Rd Wr) := Complete.lift_step0InG hRdC hWrC
  have hHMR : Complete.HashManyR C cut (f >>> cut) ((cx.rows (first0 + i)).length >>> cut)
      (step0In Host.exe rt Rd Wr) := hHM.2.toR hRdC hWrC hHM.1
  have hlab : Kraken.label! completeLabel = Host.addrOf (kq + 0) := hpq.label (j := 0) rfl
  rw [hpc, hlab, Nat.add_zero]
  refine ((Complete.entry_stepR hliftC hpq hp).of_imp fun _ _ h ↦ Or.inl h).bindR fun s1 hs1 ↦ ?_
  rcases hs1 with ⟨g1, hA1, e20, e21, e22⟩ | ⟨g1, hA1, e20, e21⟩
  · -- a group below its whole level: the climb to `complete`'s first `lock xadd`
    refine ((to_xaddR hliftC hpq hp.toPreC (j := 0) (by decide) (by rw [e21, e22, e20]; exact hHMR) hA1).of_imp
      fun _ _ h ↦ Or.inl h).monoR fun s2 h2 ↦ ?_
    rcases h2 with ⟨h6, -⟩ | h2 | ⟨g', hX, -, h20, h21, -, h22⟩
    · exact absurd h6 (by decide)
    · exact .inl h2
    · obtain ⟨hu, h39⟩ := px_counter hp.toPreC hX hCN hups
      refine .inr (.inl ⟨xadd_atomicAt hpq hX (by rw [h39]; exact hLw _ _ _ hu), ?_⟩)
      refine step1_mono (xat_of_xadd (fuel := 63) hpq rfl hp.toPreC hX (by rw [h20, e20]) (by rw [h21, e21])
        (by rw [h22, e22])) fun s3 hs3 ↦ ?_
      obtain ⟨h3, hmv3⟩ := xat_next (C := C) (M := m.dmem) hL hFb hJh hHr hπ hlanes hfa hw0 hw hcw ht hups hp0
        (fun q hq ↦ (hRd q hq).2) (fun q hq ↦ (hWr q hq).2) hcall1 hfresh1 hrep1 hR1 hQ1 hlater1 hpa hpq ht1 hpre0 hS
        hHM hKw' (fun _ h ↦ h) (fun _ _ ↦ rfl) hprotS rfl hrsp hrdi hSc hsc hpre1 hp.toPreC rfl hs3 (b := 0) (by decide)
      exact ⟨h3, hmv.trans hmv3⟩
  · -- the whole level: its climb, then the returns
    obtain ⟨-, -, stc, -, -, -, hn, -⟩ := id hA1.p
    refine ((to_xaddR hliftC hpq hp.toPreC (j := 6) (by decide)
      (Complete.HashManyR.whole (F := f >>> cut) (by rw [e21, e20]; exact hHMR) hn) hA1).of_imp
      fun _ _ h ↦ Or.inl h).bindR fun s2 h2 ↦ ?_
    rcases h2 with ⟨-, hD⟩ | h2 | ⟨g', -, h4, -⟩
    · rw [e20, e21] at hn
      refine (fill_ret (C := C) (M := m.dmem) hL hFb hJh hHr hπ hlanes hfa hw0 hw hcw ht hups hcall1 hfresh1 hrep1 hR1
        hQ1 hlater1 hn hpa ht1 hpre0 hS hKw' (fun _ h ↦ h) (fun _ _ ↦ rfl) hprotS rfl hrdi hsc hpre1 hp.toPreC
        (fun q hq ↦ ?_) (fun q hq ↦ (hWr q ((htl q).mp hq)).1) hD).monoR
        fun s3 ⟨h1, h2, h3⟩ ↦ .inr (.inr ⟨h1, h2, hmv.trans h3⟩)
      rcases hq with hq | hq | hq
      · rw [eq_add_of_inRange hq]
        exact (hRd _ (.inl ((htl _).mp (Absorb.frame_scratchRet hpre0 hS hq)))).1
      · exact (hRd q (.inr (.inl (by rwa [hpp] at hq)))).1
      · exact (hRd q (.inr (.inr (.inr (.inr hq))))).1
    · exact .done _ (.inl h2)
    · exact absurd h4 (by decide)

end

end

#guard_axioms held_rep1
#guard_axioms repMem_of_pre
#guard_axioms into_complete
#guard_axioms block_ghosts
#guard_axioms backW_remade
#guard_axioms prot_off_callee
#guard_axioms group_nodes
#guard_axioms claimed_seg

end ProverAsm.Commit.X64.Keep
