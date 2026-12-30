module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanMarks
public import ProverX64V3Clmul.Execute.ExecOnce.PlanWords
public import ProverX64V3Clmul.Execute.ExecOnce.CallReads
import ProverX64V3Clmul.Execute.SegWalk.Callees
import ProverX64V3Clmul.Execute.SegWalk.Handler
import ProverX64V3Clmul.Execute.SegWalk.Kit.Loop
import ProverX64V3Clmul.Execute.WalkMem.Bridge
import ProverX64V3Clmul.Execute.SegRun.WordMove
import ProverAsm.Model.Shim.Basic
import ProverAsm.Runtime.Ranges
import ProverAsm.Heavy

/-!
# The plan at `segments::run`'s call (x86-64)

`planSrc_call`: the plan's bytes at the call (`PlanSrc`), all among the walk's shared reads `eoReads`:

- the plan's words from the frame (`PlanWords`), its lists, their marks and the hints' stream numbers from the parts'
  loop (`mem1026`);
- the index table, a block of the function's (`IdxAt`), and the lists' hints' pointers `lq` (`HintsAt`), which the hint
  map's loop left: what the dispatch must hand over;
- the program's ops, sites and hints, which are the caller's (`ProgSrc`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.Execute
open ProverAsm.Model.End (ReadsIn OpIn HintIn)
open ProverX64V3Clmul.Execute.WalkMem
open LeanVM.Parameters (E)

@[expose] public section

/-- **The program in the entry's memory `d0`**: its ops' buffer at `ops` and its sites, all bytes the program's. -/
structure ProgSrc (c : Call) (d0 : DataMem) (cp : Compiled) (ops : BitVec 64) : Prop where
  progNw : NoWrap (c.prog + 8#64) 16
  opsPtr : WordAt d0 (c.prog + 8#64) 8 ops.toNat
  opsLen : WordAt d0 (c.prog + 16#64) 8 cp.prog.size
  op : ∀ i (hi : i < cp.prog.size), OpIn d0 (ops + BitVec.ofNat 64 (48 * i)) cp.prog[i]
  opsR : NoWrap ops (48 * cp.prog.size) ∧ ReadsIn (ProgIn c) ops (48 * cp.prog.size)
  sites : SegWalk.SitesAt d0 c.prog
  sitesR : ∀ q, SegWalk.sitesFoot d0 c.prog q → ProgIn c q
  bare : BareAt d0 c.prog

/-- **The lists' hints in the entry's memory `d0`**: list `j`'s at `lq j`, all bytes the program's. -/
def HintsAt (c : Call) (d0 : DataMem) (cp : Compiled) (lq : Nat → BitVec 64) : Prop :=
  ∀ j (hj : j < cp.hints.length), ∀ i (hi : i < cp.hints[j].2.length),
    HintIn (ProgIn c) d0 (lq j + BitVec.ofNat 64 (40 * i)) cp.hints[j].2[i]

/-- **The index table at `tab`**: a block of `4 nc` bytes that does not wrap, `at[pc]` for each instruction. -/
structure IdxAt (nc : Nat) (hs : List (Nat × List RHint)) (tab : BitVec 64) (d : DataMem) : Prop where
  at' : AtOk d tab nc (hmFold nc hs hs.length).1
  noWrap : NoWrap tab (4 * nc)

end

public section

variable [Host] {c : Call} {x : PCx} {H : StrHdr} {ss : List StrE} {ps hsv : List Nat} {lp : BitVec 64} {L : Nat}
  {lq : Nat → BitVec 64} {ln fs : Nat → Nat} {G : DataMem → Prop} {g : Nat → BitVec 64} {d : MachineData}
  {wb pb : List Region} {cp : Compiled} {ops : BitVec 64}

omit [Host] in
/-- A block's bytes are among the reads. -/
private theorem reads_blk {a : BitVec 64} {n : Nat} (h : n ≠ 0 → (a, n) ∈ pb) : ReadsIn (eoReadsOf c wb pb) a n :=
  fun _ hi ↦ .inr (.inr (.inr ⟨(a, n), h (by omega), inRange_add hi⟩))

/-- **The plan's bytes at the call.** `hs0`: the program's bytes are the entry's; `hpb`: the plan's buffers are among
`pb`, and do not wrap. -/
theorem planSrc_call (hw : WitOf c x.wit x.we) (hP : PSt c x x.T H ss ps hsv) (hF : modelAt x x.T = planFold cp x.wit)
    (hM : mem1026 c x H ss ps hsv lp L lq ln fs G d.dmem) (hW : PlanWords c cp.prog.size g (reg d .rsi) d.dmem)
    (hrsi : reg d .rsi = c.fr.base + 600#64) (hL : L = cp.hints.length)
    (hln : ∀ j (hj : j < cp.hints.length), ln j = cp.hints[j].2.length)
    (hfs : ∀ j < cp.hints.length, fs j = planFirst cp j)
    (hroom : ∀ j < cp.hints.length, fs j + ln j ≤ hsv.length) (h34 : g 34 = lp) (h45 : (g 45).toNat = L)
    (h66 : (g 66).toNat = hsv.length) (h70 : g 70 = x.hp)
    (hI : IdxAt cp.prog.size cp.hints (g 32) d.dmem) (hQ : HintsAt c c.m0.dmem cp lq) (hO : ProgSrc c c.m0.dmem cp ops)
    (hs0 : ∀ q, ProgIn c q → d.dmem.get? q = c.m0.dmem.get? q)
    (hhdr : NoWrap (c.fr.base + BitVec.ofNat 64 608) 72)
    (hpbI : cp.prog.size ≠ 0 → (g 32, 4 * cp.prog.size) ∈ pb)
    (hpbL : NoWrap lp (32 * cp.hints.length) ∧ (cp.hints.length ≠ 0 → (lp, 32 * cp.hints.length) ∈ pb))
    (hpbS : NoWrap x.hp (4 * hsv.length) ∧ ReadsIn (eoReadsOf c wb pb) x.hp (4 * hsv.length)) :
    PlanSrc (eoReadsOf c wb pb) d.dmem (reg d .rsi) cp (planIds cp x.wit) (planMark cp x.wit)
      (hmFold cp.prog.size cp.hints cp.hints.length).1
      ⟨g 32, fun pc ↦ (hmFold cp.prog.size cp.hints cp.hints.length).1.getD pc 0, lp, cp.hints.length, lq, planFirst cp,
        x.hp, hsv.length, c.prog, ops⟩ := by
  subst hL
  obtain ⟨⟨⟨-, hids⟩, -⟩, hlists, hmarks⟩ := hM
  have hidsE : planIds cp x.wit = hsv := by
    obtain ⟨strs, pr, hmod⟩ := hP.mod
    show (planFold cp x.wit).2.2.2.1 = hsv
    rw [← hF, ← hmod]
  have hpr : ∀ q, ProgIn c q → eoReadsOf c wb pb q := fun q hq ↦ eoReadsOf_program hq
  -- A word of the program's is the entry's.
  have pw : ∀ {o v : Nat}, o + 8 ≤ 216 → WordAt c.m0.dmem (c.prog + BitVec.ofNat 64 o) 8 v →
      WordAt d.dmem (c.prog + BitVec.ofNat 64 o) 8 v := fun ho hv ↦ hv.of_agree fun i hi ↦ hs0 _ (.inl (by
    rw [addr_add]
    exact inRange_add (by omega)))
  have hhr : ReadsIn (eoReadsOf c wb pb) (c.fr.base + BitVec.ofNat 64 608) 72 :=
    fun i hi ↦ .inr (.inr (.inl (inRange_add hi)))
  have e608 : c.fr.base + 600#64 + 8#64 = c.fr.base + BitVec.ofNat 64 608 := by
    rw [BitVec.add_assoc]
    rfl
  exact
    { atPtr := hW.atp
      atLen := hW.atl
      listsPtr := h34 ▸ hW.lp
      listsLen := h45 ▸ hW.ll
      streamsPtr := h70 ▸ hW.sp
      streamsLen := h66 ▸ hW.sl
      program := hW.prog
      hdr := by rw [hrsi, e608]; exact ⟨hhdr, hhr⟩
      atv := rfl
      nl := rfl
      ns := by rw [hidsE]
      ats := hI.at'
      atsR := ⟨hI.noWrap, reads_blk fun h ↦ hpbI (by omega)⟩
      list := fun j hj ↦ by
        obtain ⟨w1, w2, w3⟩ := hlists j hj
        have w2 : WordAt d.dmem (lp + BitVec.ofNat 64 (32 * j + 8)) 8 (ln j) := w2
        have w3 : WordAt d.dmem (lp + BitVec.ofNat 64 (32 * j + 16)) 8 (fs j) := w3
        rw [hln j hj] at w2
        rw [hfs j hj] at w3
        obtain ⟨v, hv, w4⟩ := hmarks j hj hj
        have hm := mark_word hw hP hF hj (hln j hj) (hfs j hj) (hroom j hj) hv
        refine ⟨w1, w2, w3, hm ▸ w4, ?_, fun m hm' ↦ ?_⟩
        · show planFirst cp j + _ ≤ _
          rw [hidsE, ← hfs j hj, ← hln j hj]
          exact hroom j hj
        · have hlt : markWord (planMark cp x.wit j) < 256 ^ 4 := (hm ▸ w4 : WordAt d.dmem _ 4 _).lt_pow
          rw [hm'] at hlt
          have hne := planMark_ne hm'
          have h' : m < 2 ^ 32 := hlt
          unfold noMark at hne
          omega
      listsR := ⟨hpbL.1, reads_blk fun h ↦ hpbL.2 (by omega)⟩
      hint := fun j hj i hi ↦ by
        have h := hQ j hj i hi
        obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hintIn_move h hs0
        obtain ⟨-, -, -, -, -, -, hn⟩ := h
        refine ⟨b1, b2, b3, b4, fun k hk ↦ hpr _ (b5 k hk), fun p hp ↦ hpr p (b6 p hp), fun s hs ↦ ?_⟩
        obtain ⟨⟨⟨p, p1, p2, p3, p4⟩, r1, r2⟩, hlt⟩ := hn s hs
        have q1 : WordAt d.dmem (lq j + BitVec.ofNat 64 (40 * i) + 24#64) 8 p.toNat :=
          p1.of_agree fun k hk ↦ hs0 _ (r1 k (by omega))
        have hr := r2 p p1
        refine ⟨⟨⟨p, q1, p2.of_agree fun k hk ↦ hs0 _ ?_, Hints.BytesAt.of_agree p3 fun k hk ↦ hs0 _ (hr k ?_), p4⟩,
          fun k hk ↦ hpr _ (r1 k hk), fun p' hp' ↦ ?_⟩, hlt⟩
        · have := r1 (8 + k) (by omega)
          rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
        · rwa [show s.toUTF8.toList.length = s.utf8ByteSize from ProverAsm.Model.Shim.length_toUTF8_toList s] at hk
        · obtain rfl : p' = p := BitVec.eq_of_toNat_eq (wordAt_unique hp' q1)
          exact fun k hk ↦ hpr _ (hr k hk)
      idsW := by rw [hidsE]; exact hids
      idsR := by rw [hidsE]; exact hpbS
      opsPtr := pw (o := 8) (by decide) hO.opsPtr
      opsLen := pw (o := 16) (by decide) hO.opsLen
      progR := by
        refine ⟨?_, fun i hi ↦ hpr _ (.inl ?_)⟩
        · exact hO.progNw
        · show InRange c.prog 216 (c.prog + 8#64 + BitVec.ofNat 64 i)
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
          exact inRange_add (by omega)
      op := fun i hi ↦ by
        obtain ⟨b1, b2, b3⟩ := hO.op i hi
        have hg : ∀ k < 48, d.dmem.get? (ops + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 k) =
            c.m0.dmem.get? (ops + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 k) := fun k hk ↦ hs0 _ (by
          rw [addr_add]
          exact hO.opsR.2 _ (by omega))
        exact ⟨b1.of_agree fun k hk ↦ hg k (by omega), fun k hk ↦ by rw [hg k hk]; exact b2 k hk,
          SegWalk.Kit.opFields_frame b3 hg⟩
      opsR := ⟨hO.opsR.1, fun i hi ↦ hpr _ (hO.opsR.2 i hi)⟩
      sites := hO.sites.of_foot fun q hq ↦ hs0 q (hO.sitesR q hq)
      sitesR := fun q hq ↦ hpr q (hO.sitesR q (SegWalk.sitesFoot_of_agree (fun q hq ↦ hs0 q (hO.sitesR q hq)) hq))
      bare := hO.bare.of_foot fun q hq ↦ hs0 q (hO.sitesR q hq) }

#guard_axioms planSrc_call

end

end ProverX64V3Clmul.Execute.ExecOnce
