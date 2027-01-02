module

public import ProverAsm.Bus.X64.Balance.Last
import ProverAsm.Bus.X64.Balance.Length
public import ProverAsm.Bus.X64.Balance.Drops
public import ProverAsm.Bus.X64.Balance.BackWalks
import all ProverAsm.Bus.X64.Balance.BackWalks
import ProverAsm.Bus.X64.Kit
import ProverAsm.Runtime.LibcWitness.Steps
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Heavy

/-!
# The return of `leaf::prove_balance` (x86-64)

`folded_step`: from the end of the share's loop (directive 5907, `AtFolded`) to the function's return (`AtReturn`), or a refused allocation in the last `send`.

`return_step`: from the return of the last `send` (directive 5925, `AtSent`) to the function's return (`AtReturn`). The code frees all that the result does not take, and moves the claims, the point and the forms to the
result. The stretch allocates nothing and has no other end.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Contract.Whir (CallKept pushed)
open ProverAsm.Bus.X64.Balance.Decompose (push sideBlks sideLay)
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open ProverAsm.Bus.X64.Balance.Rebase ProverAsm.Bus.X64.Balance.BackWalks
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier (busBits ColumnClaim)

@[expose] public section

/-- The blocks that the caller gets or keeps: the `ProverState`'s, the point's, the forms', the claims'. -/
def outBlocks (c : Call) (z : BitVec 64 × Nat) (Fs : Nat → FormBufs) (Cs : ClaimBufs) (pv : VecHdr) (s : BusState) : List (BitVec 64 × Nat) :=
  psBlocks c pv ++ vb 24 z ++ formBlocks Fs 3 ++ Cs.blocks (busProofOf c.a s).claims

/-- The offsets' block of side `l`'s layout. -/
def layBlock (c : Call) (F : Fix) (l : Nat) : List (BitVec 64 × Nat) := if (sideBlks c.a l).length = 0 then [] else [(F.offs l, 8 * (sideBlks c.a l).length)]

/-- The blocks that are freed after the moves but for the count side's weights. -/
def lateBlocks (c : Call) (F : Fix) : List (BitVec 64 × Nat) := (F.w, 384) :: (layBlock c F 2 ++ (layBlock c F 1 ++ (layBlock c F 0 ++ [(F.pub, 256)])))

/-- The frame's words that the frees after the moves read. -/
structure LateWords (c : Call) (F : Fix) (m : MachineData) : Prop where
  w : FW c m 592 F.w.toNat
  offs : ∀ l < 3, FW c m (1296 + 32 * l) (sideBlks c.a l).length ∧ FW c m (1304 + 32 * l) (F.offs l).toNat
  pub : FW c m 600 F.pub.toNat

/-- **The result is in its place**, and so is the transcript. -/
structure Given [Kraken.Labels] (c : Call) (z : BitVec 64 × Nat) (Fs : Nat → FormBufs) (Cs : ClaimBufs) (pv : VecHdr) (s : BusState) (sp : Sponge) (bytes : List UInt8) (m : MachineData) : Prop where
  sent : ∃ σ', Sent c pv sp bytes σ' m
  claims : ClaimsAt m.dmem (reg c.m0 .rdi) Cs (busProofOf c.a s).claims
  point : VecOf m.dmem (off (reg c.m0 .rdi) 24) z s.point.length ∧ EsAt m.dmem z.1 s.point
  forms : ∀ l < 3, FormsAt m.dmem (off (reg c.m0 .rdi) (48 + 24 * l)) (Fs l) (sideForms c.a s l)

end

public section

section
variable [Kraken.Labels] {c : Call}

/-- **The result's bytes are idle**, and off the stack arguments. -/
theorem AtEntry.result (h : AtEntry c) {q : BitVec 64} (hq : InRange (reg c.m0 .rdi) 120 q) :
    Idle c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.heap.blocks (balancePs c.m0) c.m0 q ∧ ∀ i < 64, q ≠ off (off (rspOf c.m0) 8) i := by
  obtain ⟨-, -, hrt, -, hmap, -, -, -, -, -, -, -, -, -, hreg, hscr, -, -, hro, -, -, -, ⟨-, -, -, hsh, hth, -⟩, -, -, -, -, -, -⟩ := h.call.pre
  have htb := h.call.tbs
  rw [htb] at hro hsh hth
  obtain ⟨⟨hrw, hpw⟩, hrt', hap⟩ := hro
  have hr : (reg c.m0 .rdi, 120) ∈ (reg c.m0 .rdi, 120) :: c.a.ps.regions (balancePs c.m0) := List.mem_cons_self
  have hr' : (reg c.m0 .rdi, 120) ∈ (off (rspOf c.m0) 8, 64) :: ((reg c.m0 .rdi, 120) :: c.a.ps.regions (balancePs c.m0)) ++ [(c.tb + addrOf inTaskDtpoffLabel, 1)] := List.mem_append_left _ (List.mem_cons_of_mem _ hr)
  have htask : (c.tb + addrOf inTaskDtpoffLabel, 1) ∈ (off (rspOf c.m0) 8, 64) :: ((reg c.m0 .rdi, 120) :: c.a.ps.regions (balancePs c.m0)) ++ [(c.tb + addrOf inTaskDtpoffLabel, 1)] := List.mem_append_right _ (List.mem_singleton_self _)
  have hin : InRegions ((reg c.m0 .rdi, 120) :: c.a.ps.regions (balancePs c.m0)) q := ⟨_, hr, hq⟩
  have hin' : InRegions ((off (rspOf c.m0) 8, 64) :: ((reg c.m0 .rdi, 120) :: c.a.ps.regions (balancePs c.m0)) ++ [(c.tb + addrOf inTaskDtpoffLabel, 1)]) q := ⟨_, hr', hq⟩
  obtain ⟨g1, g2, g3⟩ := hreg.1 _ hr
  obtain ⟨i, hi, e⟩ := exists_off hq
  have hm : (c.m0.dmem.get? q).isSome := e ▸ hmap i hi
  have hs : ¬ InRegions (c.sc.regions c.T) q := fun hx ↦ hscr q hx hin
  refine ⟨⟨hm, ⟨fun hx ↦ ?_, fun hx ↦ ?_, fun ⟨r, hr, hx⟩ ↦ ?_⟩, Fragment.not_scratchRet_of_offStack hrt.1 g1 hq, fun he ↦ ?_, fun l hl i hi he ↦ g3 l hl i hi (he ▸ hq), fun hT hx ↦ ?_⟩, fun i hi he ↦ ?_⟩
  · rcases hx with hx | hx | ⟨j, hj, hx⟩
    · rw [e] at hx
      exact g2 i hi hx
    · exact not_none_of_some hm hx
    · exact hs (line_region hj hx)
  · rcases hx with hx | hx | ⟨j, hj, hx⟩
    · exact (hsh q (.inl hx)).2.2.2 (inRegions_app.mpr (.inr (inRegions_app.mpr (.inl hin'))))
    · exact (hsh q (.inr hx)).2.2.2 (inRegions_app.mpr (.inr (inRegions_app.mpr (.inl hin'))))
    · exact hs (cell_region hj hx)
  · exact not_both_of_apart ((List.pairwise_cons.mp hreg.2).1 r hr) g1.1 (hreg.1 r (List.mem_cons_of_mem _ hr)).1.1 hq hx
  · exact not_both_of_apart ((List.pairwise_append.mp hpw).2.2 _ (List.mem_cons_of_mem _ hr) _ (List.mem_singleton_self _)) g1.1 (hrw _ htask).1.1 hq (by rw [he]; exact inRange_self Nat.zero_lt_one)
  · have h5 := (hth hT q hx).2.2.2.2 _ (List.mem_append_left _ hr') hq
    exact not_both_of_apart (hap _ h5 _ hr') (hrt' _ h5).1.1 (hrt' _ h5).1.1 hq hq
  · have hpw' := (List.pairwise_cons.mp (List.cons_append ▸ hpw)).1
    exact not_both_of_apart (hpw' _ (List.mem_append_left _ hr)) (hrw _ List.mem_cons_self).1.1 g1.1 (he ▸ inRange_lt' hi) hq

end

/-! ## Headers as words -/

theorem VecOf.words {d : DataMem} {a : BitVec 64} {b : BitVec 64 × Nat} {len : Nat} (h : VecOf d a b len) :
    WordAt d a 8 b.2 ∧ WordAt d (off a 8) 8 b.1.toNat ∧ WordAt d (off a 16) 8 len := by
  obtain ⟨⟨cap, h1, h2, h3, -⟩, h4⟩ := h
  exact ⟨ProverAsm.Bus.X64.wordAt_of_usizeAt h4, ProverAsm.Bus.X64.wordAt_of_usizeAt h2, ProverAsm.Bus.X64.wordAt_of_usizeAt h3⟩

/-- **A moved header.** -/
theorem VecOf.of_words {d d' : DataMem} {a p : BitVec 64} {b : BitVec 64 × Nat} {len : Nat} (h : VecOf d a b len) (h1 : WordAt d' p 8 b.2) (h2 : WordAt d' (off p 8) 8 b.1.toNat) (h3 : WordAt d' (off p 16) 8 len) :
    VecOf d' p b len := by
  have hle := h.le
  obtain ⟨⟨cap, c1, -, -, -, c5, c6, c7⟩, h4⟩ := h
  obtain rfl : cap = b.2 := (ProverAsm.Bus.X64.wordAt_of_usizeAt c1).2.symm.trans (ProverAsm.Bus.X64.wordAt_of_usizeAt h4).2
  have u1 := ProverAsm.Bus.X64.usizeAt_of_wordAt h1 (word_lt h1)
  exact ⟨⟨_, u1, ProverAsm.Bus.X64.usizeAt_of_wordAt h2 (word_lt h2), ProverAsm.Bus.X64.usizeAt_of_wordAt h3 (word_lt h3), hle, c5, c6, c7⟩, u1⟩

theorem mem_vb {n : Nat} {b : BitVec 64 × Nat} : vb n b = if b.2 = 0 then [] else [(b.1, n * b.2)] := rfl

section
variable [Kraken.Labels] {c : Call} {F : Fix} {z : BitVec 64 × Nat} {Fs : Nat → FormBufs} {Cs : ClaimBufs} {pv : VecHdr} {s : BusState} {sp : Sponge} {bytes : List UInt8} {σ1 σ2 : RtState} {m m' : MachineData}

omit [Kraken.Labels] in
/-- The transcript where the `ProverState` and its blocks are the same and live. -/
theorem Sent.keep (h : Sent c pv sp bytes σ1 m) (hl : ∀ b ∈ psBlocks c pv, b ∈ σ1.live → b ∈ σ2.live) (hp : ∀ q, InRange (balancePs c.m0) 288 q → m'.dmem.get? q = m.dmem.get? q) (ho : OwnSame (psBlocks c pv) m.dmem m'.dmem) :
    Sent c pv sp bytes σ2 m' :=
  ⟨h.1, ProverAsm.Transcript.X64Tier.ProverStateAt.keepF_rt (R := fun q ↦ m'.dmem.get? q ≠ m.dmem.get? q) h.2 hl (fun _ hq ↦ not_not.mp hq) fun q ⟨r, hr, hq⟩ hn ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hn (hp q hq)
    · exact hn (ho r hr q hq)⟩

end

/-! ## The moves -/

section
variable [Host] {k : Nat} {c : Call} {F : Fix} {z : BitVec 64 × Nat} {Fs : Nat → FormBufs} {Cs : ClaimBufs} {pv : VecHdr} {s : BusState} {sp : Sponge} {bytes : List UInt8}
  {lines : Nat → BitVec 64 × Nat} {st : MachineState} {m1 : MachineData} {Sr : Nat}

set_option quotPrecheck false in
/-- `Left` for this call, from the entry `mb`. -/
local notation "Left'" => Left c.rt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.heap.blocks (balancePs c.m0)

/-- What the moves read, in the frame. -/
structure MoveWords (c : Call) (F : Fix) (z : BitVec 64 × Nat) (Fs : Nat → FormBufs) (Cs : ClaimBufs) (s : BusState) (m : MachineData) : Prop where
  late : LateWords c F m
  out : FW c m 1288 (reg c.m0 .rdi).toNat
  cw : FW c m 240 F.cw.toNat
  point : PointOk c z s.point m
  claims : ClaimsAt m.dmem (bf c.m0 248) Cs (busProofOf c.a s).claims
  forms : ∀ l < 3, FormsAt m.dmem (bf c.m0 (1888 + 24 * l)) (Fs l) (sideForms c.a s l)

/-- **The moves to the result and the free of the count side's weights** (directives 5934 to 5954). From here on the entry is the one with the result in place. -/
theorem move_step (hB0 : FreeSpec c.rt Sr) (hSr : Sr + 2464 ≤ c.S) (hp : Placed balanceCode k) (hE : AtEntry c)
    (hn : ((F.cw, 384) :: lateBlocks c F ++ outBlocks c z Fs Cs pv s).Nodup) (h : Left' c.m0 lines (outBlocks c z Fs Cs pv s) ((F.cw, 384) :: lateBlocks c F) m1 st.data)
    (hole : HoleKept c.m0 st.data) (hw : MoveWords c F z Fs Cs s st.data) {σ1 : RtState} (hsent : Sent c pv sp bytes σ1 st.data) (hpc : st.pc = Host.addrOf (k + 5934)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ d m2, SameOutside c.m0.dmem d (InRange (reg c.m0 .rdi) 120) ∧ Kept c.m0.dmem d ∧ HoleKept c.m0 m2 ∧ LateWords c F m2 ∧ Given c z Fs Cs pv s sp bytes m2 ∧
      st'.pc = Host.addrOf (k + 5954) ∧ Left' { c.m0 with dmem := d } lines (outBlocks c z Fs Cs pv s) (lateBlocks c F) m2 st'.data ∧ reg st'.data .rbx = (Kraken.label! "free").toBitVec) st := by
  have H := hE.home
  have hA := hE.args
  have hg := hE.argGot
  have hS : 2464 ≤ c.S := by omega
  obtain ⟨⟨σ', own, hk, hm⟩, -⟩ := h
  have hI := fun q (hq : InRange (reg c.m0 .rdi) 120 q) ↦ (hE.result hq).1
  have hreg := hE.call.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 (reg c.m0 .rdi, 120) List.mem_cons_self
  have hnw : NoWrap (reg c.m0 .rdi) 120 := hreg.1.1
  have hmapR : ∀ q, InRange (reg c.m0 .rdi) 120 q → (st.data.dmem.get? q).isSome := fun q hq ↦ by
    obtain ⟨freed, hf, -, hK⟩ := hk.run
    exact hK q (fun hx ↦ hx.elim (hI q hq).still.1 fun ⟨r, hr, hin⟩ ↦ (hI q hq).still.2.2 ⟨r, List.mem_cons_of_mem _ (hf r hr), hin⟩) (hI q hq).map
  have seenR : Seen c.S c.m0 64 st.data.dmem (reg c.m0 .rdi, 120) := ⟨by show 0 < 120; decide, hnw, fun i hi ↦ hmapR _ (inRange_lt' hi), fun q hq ↦ (hI q hq).stack, fun i hi hq ↦ (hE.result hq).2 i hi rfl⟩
  have hgot := (got_at hk).1 _ free_sym
  have hrs' : ∀ r ∈ [(gotAddr "free", 8), (reg c.m0 .rdi, 120)], Seen c.S c.m0 64 st.data.dmem r := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact got_seen H hg hk free_sym
    · exact seenR
  have hpw : ([(gotAddr "free", 8), (reg c.m0 .rdi, 120)] : List (BitVec 64 × Nat)).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
    refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.mp hr]
    refine Fragment.apart_of_disjoint (show 0 < 8 by decide) (show 0 < 120 by decide) hgot.2.1 hnw fun q hq hq' ↦ ?_
    obtain ⟨i, hi, e⟩ := exists_off hq
    exact (hI q hq').got _ free_sym i hi e
  have hfm := frameReg_map H hA hk (F := 2456) hS
  -- The words.
  obtain ⟨c1, c2, c3⟩ := hw.claims.1.words
  obtain ⟨p1, p2, p3⟩ := hw.point.1.words
  have hf := fun l hl ↦ (hw.forms l hl).1.words
  rw [bf_off] at c2 c3 p2 p3
  let fv : Nat → BitVec 64 := fun i ↦ if i % 3 = 1 then (Fs (i / 3)).buf else 6#64
  have hfv : ∀ i < 9, FW c st.data (1888 + 8 * i) (fv i).toNat := fun i hi ↦ by
    obtain ⟨f1, f2, f3⟩ := hf (i / 3) (by omega)
    rw [bf_off] at f2 f3
    interval_cases i
    · exact f1
    · exact f2
    · exact f3
    · exact f1
    · exact f2
    · exact f3
    · exact f1
    · exact f2
    · exact f3
  let vs : List (BitVec 64) := [reg c.m0 .rdi, F.cw, BitVec.ofNat 64 Cs.buf.2, Cs.buf.1, BitVec.ofNat 64 (busProofOf c.a s).claims.length, BitVec.ofNat 64 z.2, z.1, BitVec.ofNat 64 s.point.length,
    fv 0, fv 1, fv 2, fv 3, fv 4, fv 5, fv 6, fv 7, fv 8]
  have hrs : atM.regions (ghosts c.m0 2456 (vals vs)) = frameReg c.m0 2456 64 :: [(gotAddr "free", 8), (reg c.m0 .rdi, 120)] := rfl
  have hwf := tmpl_wf (st := st) (k := k) H hA (F := 2456) hS hfm hrs hrs' hpw
  refine tmpl_walk (s0 := st) H hA (F := 2456) hS hfm hp wM ⟨rfl, rfl, rfl⟩ hrs hrs' hpw hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun p hp' ↦ ?_) ⟨rfl, trivial⟩ (.refl _) ⟨fun st1 hl _ ↦ ?_, trivial⟩
  · obtain rfl := List.mem_singleton.mp hp'
    exact hk.rsp.trans (body_rsp 2456)
  · have fin : ∀ {o v : Nat} {x : BitVec 64}, FW c st.data o v → x.toNat = v → WordAt st.data.dmem ((frameReg c.m0 2456 64).1 + BitVec.ofNat 64 (o + 8)) 8 x.toNat := fun h e ↦ word_in (F := 2456) h e
    have hw' : w = ⟨1, 0, 8, .label "free"⟩ ∨ w = fw 1288 (.ptr 2 0) ∨ w = fw 240 (.var 20) ∨ w = fw 248 (.var 21) ∨ w = fw 256 (.var 22) ∨ w = fw 264 (.var 23) ∨ w = fw 1392 (.var 24) ∨ w = fw 1400 (.var 25) ∨
        w = fw 1408 (.var 26) ∨ ∃ i < 9, w = fw (1888 + 8 * i) (.var (27 + i)) := by
      simp only [atM, tmpl, List.mem_cons, List.mem_map, List.mem_range] at hw'
      rcases hw' with h | h | h | h | h | h | h | h | h | ⟨i, hi, h⟩
      all_goals first | exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨i, hi, h.symm⟩)))))))) | tauto
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, hi, rfl⟩
    · refine ⟨rfl, ?_⟩
      show WordAt _ (gotAddr "free" + BitVec.ofNat 64 0) 8 _
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hgot.1
    · exact ⟨rfl, fin (x := reg c.m0 .rdi + BitVec.ofInt 64 0) hw.out (by rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])⟩
    · exact ⟨rfl, fin (x := F.cw) hw.cw rfl⟩
    · exact ⟨rfl, fin c1 (ofNat_lt (word_lt c1))⟩
    · exact ⟨rfl, fin (x := Cs.buf.1) c2 rfl⟩
    · exact ⟨rfl, fin c3 (ofNat_lt (word_lt c3))⟩
    · exact ⟨rfl, fin p1 (ofNat_lt (word_lt p1))⟩
    · exact ⟨rfl, fin (x := z.1) p2 rfl⟩
    · exact ⟨rfl, fin p3 (ofNat_lt (word_lt p3))⟩
    · refine ⟨rfl, ?_⟩
      have := fin (x := fv i) (hfv i hi) rfl
      interval_cases i <;> exact this
  · obtain rfl := List.mem_singleton.mp hp'
    rfl
  -- What the moves write.
  have hs1 : SameOutside st.data.dmem st1.data.dmem fun q ↦ InRange (reg c.m0 .rdi) 120 q ∨ ((rspOf c.m0).toNat - 2464 ≤ q.toNat ∧ q.toNat < (rspOf c.m0).toNat - 2456) := fun q hq ↦ by
    refine hl.1.sameOutside_within hwf (lim := [(0, 0, 8), (2, 0, 120)]) (by decide +kernel) q fun ⟨p, hp', b, n, hb, h3, h4⟩ ↦ hq ?_
    have h0 := H.sub (n := 2464) hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans (show _ = some (frameReg c.m0 2456 64) from rfl)))
      have h3 : (rspOf c.m0 - BitVec.ofNat 64 2464).toNat + 0 ≤ q.toNat := h3
      have h4 : q.toNat < (rspOf c.m0 - BitVec.ofNat 64 2464).toNat + 8 := h4
      rw [h0] at h3 h4
      have := H.rsp
      exact .inr ⟨by omega, by omega⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans (show _ = some (reg c.m0 .rdi, 120) from rfl)))
      exact .inl ((inRange_iff hnw).mpr (by simp only at h3 h4; omega))
  have hk1 : Kept st.data.dmem st1.data.dmem := hl.1.kept_ro hwf
  have hV : ∀ q : BitVec 64, ((rspOf c.m0).toNat - 2464 ≤ q.toNat ∧ q.toNat < (rspOf c.m0).toNat - 2456) → scratchRet c.m0 c.S q ∧ (scratch c.m0 c.S q ∧ ¬ InRange (rspOf c.m0 - 48#64) 48 q) := fun q hq ↦ by
    have := H.rsp
    exact ⟨H.stkR.mpr (by omega), H.stk.mpr (by omega), fun hx ↦ by have := (H.pushes (by omega)).mp hx; omega⟩
  -- The other entry.
  let g : Nat → UInt8 := fun i ↦ (st1.data.dmem.get? (reg c.m0 .rdi + BitVec.ofNat 64 i)).getD 0
  obtain ⟨d, hdd⟩ : ∃ d, d = writeBytes c.m0.dmem (reg c.m0 .rdi) g 120 := ⟨_, rfl⟩
  have hget := fun q ↦ get?_writeBytes c.m0.dmem (reg c.m0 .rdi) q g 120 (by decide)
  have hd1 : SameOutside c.m0.dmem d (InRange (reg c.m0 .rdi) 120) := fun q hq ↦ by
    rw [hdd, hget q]
    exact ite_eq_right hq
  have hd2 : Kept c.m0.dmem d := hdd ▸ kept_writeBytes _ _ _ _
  have hd3 : ∀ q, InRange (reg c.m0 .rdi) 120 q → st1.data.dmem.get? q = d.get? q := fun q hq ↦ by
    rw [hdd, hget q, ite_eq_left (show (q - reg c.m0 .rdi).toNat < 120 from hq)]
    show _ = some ((st1.data.dmem.get? (reg c.m0 .rdi + BitVec.ofNat 64 (q - reg c.m0 .rdi).toNat)).getD 0)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hk1 q (hmapR q hq))
    rw [hv]
    rfl
  have rg : ∀ {r : Reg64} {x : Sym}, wM.S0.reg r = some x → reg st1.data r = x.eval (atM.envAt k (ghosts c.m0 2456 (vals vs)) st.data) := fun h ↦ tmpl_reg (st := st) hl h
  have hsp1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2464 := (rg (r := .rsp) (x := .ptr 0 0) (by decide +kernel)).trans (by
    show rspOf c.m0 - BitVec.ofNat 64 2464 + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  have hkb := Rebase.CallKept.onto H hI hd1 hd2 hk (by omega) hsp1 hl.1.df hk1 hs1 (fun q hq ↦ .inl (hV q hq).2) hd3
  have Hb := Rebase.Home.onto H hI hd1 hd2
  have hAb := Rebase.Args.onto H hI hd1 hd2 hA
  -- What is the same: the blocks, the `ProverState`, the frame.
  have hoS : OwnSame own st.data.dmem st1.data.dmem := fun b hb q hq ↦ hs1 q fun hx ↦ hx.elim
    (fun hx ↦ (hk.own_src hb hq).elim (hI q hx).still.1 fun ⟨r, hr, hin⟩ ↦ (hI q hx).still.2.2 ⟨r, List.mem_cons_of_mem _ hr, hin⟩) fun hx ↦ hk.own_stk H hb hq (hV q hx).1
  have hpsS : ∀ q, InRange (balancePs c.m0) 288 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hs1 q fun hx ↦ hx.elim (fun hx ↦ (hI q hx).still.2.2 ⟨_, List.mem_cons_self, hq⟩) fun hx ↦
    H.stk_blocks (hV q hx).1 ⟨_, List.mem_cons_self, hq⟩
  have hfS : ∀ {o v : Nat}, o + 8 ≤ 2456 → FW c st.data o v → FW c st1.data o v := fun {o v} ho hw ↦ hw.of_agree fun i hi ↦ hs1 _ fun hx ↦ by
    have hb := bf_nat hE (by omega) (o := o + i) (by omega)
    have := H.rsp
    rw [← bf_off] at hb
    have hb : (bf c.m0 o + BitVec.ofNat 64 i).toNat = (rspOf c.m0).toNat - 2456 + (o + i) := hb
    exact hx.elim (fun hx ↦ (hI _ hx).stack (H.stkR.mpr (by omega))) fun hx ↦ by omega
  have hKo : OwnSame (outBlocks c z Fs Cs pv s) st.data.dmem st1.data.dmem := hoS.sub fun b hb ↦ hm b (List.mem_append_right _ hb)
  have rw1 : ∀ {o : Nat} {x : Sym}, hasWord atM wM.S0 2 o x = true → WordAt st1.data.dmem (off (reg c.m0 .rdi) o) 8 (x.eval (atM.envAt k (ghosts c.m0 2456 (vals vs)) st.data)).toNat := fun h ↦
    leaf_word hl.1 h (show (atM.regions (ghosts c.m0 2456 (vals vs)))[2]? = some (reg c.m0 .rdi, 120) from rfl)
  have oz : off (reg c.m0 .rdi) 0 = reg c.m0 .rdi := BitVec.add_zero _
  have oo : ∀ x y, off (off (reg c.m0 .rdi) x) y = off (reg c.m0 .rdi) (x + y) := fun x y ↦ by simp only [off, BitVec.add_assoc, BitVec.ofNat_add]
  have q1 := rw1 (o := 0) (x := .var 21) (by decide +kernel)
  have q2 := rw1 (o := 8) (x := .var 22) (by decide +kernel)
  have q3 := rw1 (o := 16) (x := .var 23) (by decide +kernel)
  have q4 := rw1 (o := 24) (x := .var 24) (by decide +kernel)
  have q5 := rw1 (o := 32) (x := .var 25) (by decide +kernel)
  have q6 := rw1 (o := 40) (x := .var 26) (by decide +kernel)
  have q7 : ∀ i < 9, WordAt st1.data.dmem (off (reg c.m0 .rdi) (48 + 8 * i)) 8 (fv i).toNat := fun i hi ↦ by
    have : hasWord atM wM.S0 2 (48 + 8 * i) (.var (27 + i)) = true := by interval_cases i <;> decide +kernel
    have := rw1 this
    interval_cases i <;> exact this
  have v1 : WordAt st1.data.dmem (reg c.m0 .rdi) 8 Cs.buf.2 := by
    have q1 : WordAt st1.data.dmem (off (reg c.m0 .rdi) 0) 8 (BitVec.ofNat 64 Cs.buf.2).toNat := q1
    rwa [ofNat_lt (word_lt c1), oz] at q1
  have v3 : WordAt st1.data.dmem (off (reg c.m0 .rdi) 16) 8 (busProofOf c.a s).claims.length := by
    have q3 : WordAt st1.data.dmem (off (reg c.m0 .rdi) 16) 8 (BitVec.ofNat 64 (busProofOf c.a s).claims.length).toNat := q3
    rwa [ofNat_lt (word_lt c3)] at q3
  have v4 : WordAt st1.data.dmem (off (reg c.m0 .rdi) 24) 8 z.2 := by
    have q4 : WordAt st1.data.dmem (off (reg c.m0 .rdi) 24) 8 (BitVec.ofNat 64 z.2).toNat := q4
    rwa [ofNat_lt (word_lt p1)] at q4
  have v6 : WordAt st1.data.dmem (off (reg c.m0 .rdi) 40) 8 s.point.length := by
    have q6 : WordAt st1.data.dmem (off (reg c.m0 .rdi) 40) 8 (BitVec.ofNat 64 s.point.length).toNat := q6
    rwa [ofNat_lt (word_lt p3)] at q6
  have inK : ∀ {b}, b ∈ psBlocks c pv ∨ b ∈ vb 24 z ∨ b ∈ formBlocks Fs 3 ∨ b ∈ Cs.blocks (busProofOf c.a s).claims → b ∈ outBlocks c z Fs Cs pv s := fun {b} hx ↦ by
    rcases hx with hx | hx | hx | hx
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))
    · exact List.mem_append_left _ (List.mem_append_right _ hx)
    · exact List.mem_append_right _ hx
  have given : Given c z Fs Cs pv s sp bytes st1.data := by
    refine ⟨⟨σ1, hsent.keep (fun _ _ h ↦ h) hpsS (hKo.sub fun b hb ↦ inK (.inl hb))⟩, hw.claims.moved (hw.claims.1.of_words v1 q2 v3) hKo fun b hb ↦ inK (.inr (.inr (.inr hb))),
      ⟨hw.point.1.of_words v4 (by rw [oo]; exact q5) (by rw [oo]; exact v6), (Eqs.ofOwn hKo (held_vb (fun b hb ↦ inK (.inr (.inl hb))) hw.point.1.le)).es hw.point.2⟩, fun l hl ↦ ?_⟩
    have f0 := q7 (3 * l) (by omega)
    have f1 := q7 (3 * l + 1) (by omega)
    have f2 := q7 (3 * l + 2) (by omega)
    refine (hw.forms l hl).moved ((hw.forms l hl).1.of_words ?_ ?_ ?_) hKo fun b hb ↦ inK (.inr (.inr (.inl (formBlocks_mem hl b hb))))
    · interval_cases l <;> exact f0
    · rw [oo]; interval_cases l <;> exact f1
    · rw [oo]; interval_cases l <;> exact f2
  have late : LateWords c F st1.data := ⟨hfS (by omega) hw.late.w, fun l hl ↦ ⟨hfS (by omega) (hw.late.offs l hl).1, hfS (by omega) (hw.late.offs l hl).2⟩, hfS (by omega) hw.late.pub⟩
  have hole1 : HoleKept c.m0 st1.data := fun q h1 h2 ↦ by
    rw [hs1 q fun hx ↦ hx.elim (fun hx ↦ not_none_of_some (hI q hx).map h2) fun hx ↦ not_none_of_some (H.stk_rt (hV q hx).1).1 h2]
    exact hole q h1 h2
  refine (freed (b := (F.cw, 384)) (R := lateBlocks c F) Hb hAb hB0 hSr hn .refl hm hkb hl.2.2.1 hl.2.2.2 (rg (r := .rdi) (x := .var 20) (by decide +kernel))).mono fun st' ⟨g1, g2, g3⟩ ↦
    ⟨d, st1.data, hd1, hd2, hole1, late, given, g1, g2, (g3 .rbx rfl).trans (rg (r := .rbx) (x := .label "free") (by decide +kernel))⟩

/-! ## The frees after the moves, and the return -/

omit [Host] in
/-- The two words of side `l`'s layout, as the template has them. -/
theorem lay_words {m mb : MachineData} (hr : rspOf mb = rspOf c.m0) (h : LateWords c F m) {l : Nat} (hl : l < 3) :
    WordAt m.dmem ((frameReg mb 2456 64).1 + BitVec.ofNat 64 (1296 + 32 * l + 8)) 8 (BitVec.ofNat 64 (sideBlks c.a l).length).toNat ∧
      WordAt m.dmem ((frameReg mb 2456 64).1 + BitVec.ofNat 64 (1304 + 32 * l + 8)) 8 (F.offs l).toNat := by
  obtain ⟨h1, h2⟩ := h.offs l hl
  have e : frameReg mb 2456 64 = frameReg c.m0 2456 64 := by rw [frameReg, frameReg, hr]
  rw [e]
  exact ⟨word_in (F := 2456) h1 (ofNat_lt (word_lt h1)), word_in (F := 2456) h2 rfl⟩

/-- **From the free of the weights to the return** (directives 5954 to 5980), from the entry `mb` with the result in place. -/
theorem end_step (hB0 : FreeSpec c.rt Sr) (hSr : Sr + 2464 ≤ c.S) (hp : Placed balanceCode k) (hE : AtEntry c) {d : DataMem} (hd1 : SameOutside c.m0.dmem d (InRange (reg c.m0 .rdi) 120)) (hd2 : Kept c.m0.dmem d)
    (hn : (lateBlocks c F ++ outBlocks c z Fs Cs pv s).Nodup) (hole : HoleKept c.m0 m1) (hw : LateWords c F m1) (hgv : Given c z Fs Cs pv s sp bytes m1)
    (hwk : transcriptRun (busAt c.a.L c.a.colsA 3) c.a.ps.sponge = some (s, sp, bytes))
    (h : Left' { c.m0 with dmem := d } lines (outBlocks c z Fs Cs pv s) (lateBlocks c F) m1 st.data) (hbx : reg st.data .rbx = (Kraken.label! "free").toBitVec) (hpc : st.pc = Host.addrOf (k + 5954)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', AtReturn c z Fs Cs pv s sp bytes σ' st') st := by
  have H0 := hE.home
  have hS : 2464 ≤ c.S := by omega
  have hI := fun q (hq : InRange (reg c.m0 .rdi) 120 q) ↦ (hE.result hq).1
  have H := Rebase.Home.onto H0 hI hd1 hd2
  have hA := Rebase.Args.onto H0 hI hd1 hd2 hE.args
  have hD0 := run_onto H0 hI hd1 hd2
  have hg := hE.argGot
  obtain ⟨mb, hmb⟩ : ∃ mb, mb = { c.m0 with dmem := d } := ⟨_, rfl⟩
  have hrsp : rspOf mb = rspOf c.m0 := by rw [hmb]; rfl
  have hregs : ∀ r, reg mb r = reg c.m0 r := fun r ↦ by rw [hmb]
  have hrt : retOf mb = retOf c.m0 := by
    rw [hmb]
    unfold retOf
    show Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt d (rspOf c.m0) 8).getD 0)) = Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt c.m0.dmem (rspOf c.m0) 8).getD 0))
    have h1 := H0.rsp
    rw [loadInt_congr fun i hi ↦ hd1 _ fun hx ↦ (hI _ hx).stack (H0.stkR.mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega))]
  have hg : ∀ i < 64, GotApart (off (off (rspOf mb) 8) i) 1 := by rw [hrsp]; exact hg
  rw [← hmb] at H hA h hD0
  have hmbd : mb.dmem = d := by rw [hmb]
  have lb : ∀ l, layBlock c F l = if (sideBlks c.a l).length = 0 then [] else [(F.offs l, 8 * (sideBlks c.a l).length)] := fun _ ↦ rfl
  have fw' : ∀ {o v : Nat} {x : BitVec 64} {m : MachineData}, FW c m o v → x.toNat = v → WordAt m.dmem ((frameReg mb 2456 64).1 + BitVec.ofNat 64 (o + 8)) 8 x.toNat := fun h e ↦ by
    have e' : frameReg mb 2456 64 = frameReg c.m0 2456 64 := by rw [frameReg, frameReg, hrsp]
    rw [e']
    exact word_in (F := 2456) h e
  have hw' : ∀ {R m}, Left' mb lines (outBlocks c z Fs Cs pv s) R m1 m → LateWords c F m := fun {R m} h ↦ by
    have key : ∀ {o v : Nat}, o + 8 ≤ 2528 → FW c m1 o v → FW c m o v := fun ho hx ↦ by
      have e : ∀ o, slot mb 2456 o = bf c.m0 o := fun o ↦ by unfold slot bf; rw [hrsp]
      have := h.2.word ho (by rw [e]; exact hx)
      rwa [e] at this
    exact ⟨key (by omega) hw.w, fun l hl ↦ ⟨key (by omega) (hw.offs l hl).1, key (by omega) (hw.offs l hl).2⟩, key (by omega) hw.pub⟩
  unfold lateBlocks at hn h
  -- `w`.
  refine (free_one (vs := [F.w]) H hA hg hp hS hB0 hSr (b := (F.w, 384)) hn h (A := atF) rfl wF hpc (fun p hp' ↦ ?_) (fun w hw'' ↦ ?_) (by decide +kernel) (by decide +kernel) (dv := .var 19) (by decide +kernel) rfl).bind
    fun st1 ⟨hpc1, h1⟩ ↦ ?_
  · rw [List.mem_singleton.mp hp']
    exact hbx
  · rw [List.mem_singleton.mp hw'']
    exact ⟨rfl, fw' (x := F.w) (hw' h).w rfl⟩
  have n1 : (layBlock c F 2 ++ (layBlock c F 1 ++ (layBlock c F 0 ++ [(F.pub, 256)])) ++ outBlocks c z Fs Cs pv s).Nodup := (List.nodup_cons.mp hn).2
  -- The layouts' offsets.
  have lay : ∀ {l i ret : Nat} {R : List (BitVec 64 × Nat)} {st : MachineState} {S0 S1 : SState}, l < 3 → (layBlock c F l ++ R ++ outBlocks c z Fs Cs pv s).Nodup → Left' mb lines (outBlocks c z Fs Cs pv s) (layBlock c F l ++ R) m1 st.data →
      NativeRustcX64.Sym.run ProverX64V3Clmul.Bus.LeafProveBalance.code BackWalks.jt BackWalks.cuts (atL i l ret).i (atL i l ret).S = some [(⟨[(.cmp .eq .W64 (.var 19) (.lit 0), true)], S0, .at ret⟩ : Leaf), ⟨[(.cmp .eq .W64 (.var 19) (.lit 0), false)], S1, .call "free" ret⟩] → st.pc = Host.addrOf (k + i) →
      S0.reg .rsp = some (.ptr 0 (8 : Nat)) → S1.reg .rsp = some (.ptr 0 (0 : Nat)) → writesWithin S0 [] = true → writesWithin S1 [(0, 0, 8)] = true → S1.reg .rdi = some (.var 20) →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + ret) ∧ Left' mb lines (outBlocks c z Fs Cs pv s) R m1 st'.data) st := fun {l i ret R st S0 S1} hl hn h hw0 hpc r0 r1 w0 w1 rd ↦ by
    obtain ⟨g1, g2⟩ := lay_words hrsp (hw' h) hl
    refine (free_or_skip (vs := [BitVec.ofNat 64 (sideBlks c.a l).length, F.offs l]) (n := (sideBlks c.a l).length) (b := (F.offs l, 8 * (sideBlks c.a l).length)) H hA hg hp hS hB0 hSr hn h (A := atL i l ret) rfl hw0 hpc
      (fun p hp' ↦ by cases hp') (fun w hw'' ↦ ?_) (ofNat_lt (word_lt ((hw' h).offs l hl).1)) r0 r1 w0 w1 rd rfl [] fun p hp' ↦ by cases hp').mono fun st' ⟨g1, g2, _⟩ ↦ ⟨g1, g2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw''
    rcases hw'' with rfl | rfl
    · exact ⟨rfl, g1⟩
    · exact ⟨rfl, g2⟩
  refine (lay (l := 2) (by decide) n1 h1 wL2 hpc1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).bind fun st2 ⟨hpc2, h2⟩ ↦ ?_
  have n2 := n1
  rw [List.append_assoc] at n2
  have n2 := (List.nodup_append.mp n2).2.1
  refine (lay (l := 1) (by decide) n2 h2 wL1 hpc2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).bind fun st3 ⟨hpc3, h3⟩ ↦ ?_
  have n3 := n2
  rw [List.append_assoc] at n3
  have n3 := (List.nodup_append.mp n3).2.1
  refine (lay (l := 0) (by decide) n3 h3 wL0 hpc3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).bind fun st4 ⟨hpc4, h4⟩ ↦ ?_
  have n4 := n3
  rw [List.append_assoc] at n4
  have n4 := (List.nodup_append.mp n4).2.1
  -- The bytecode's columns.
  refine (free_one (vs := [F.pub]) H hA hg hp hS hB0 hSr (b := (F.pub, 256)) (R := []) n4 h4 (A := atC) rfl wC hpc4 (fun p hp' ↦ by cases hp') (fun w hw'' ↦ ?_) (by decide +kernel) (by decide +kernel) (dv := .var 19)
    (by decide +kernel) rfl).bind fun st5 ⟨hpc5, h5⟩ ↦ ?_
  · rw [List.mem_singleton.mp hw'']
    exact ⟨rfl, fw' (x := F.pub) (hw' h4).pub rfl⟩
  have n5 := (List.nodup_cons.mp n4).2
  clear h h1 h2 h3 h4 n1 n2 n3 n4 hpc hpc1 hpc2 hpc3 hpc4 lay
  -- The registers and the return.
  obtain ⟨⟨σ', own, hk, hm⟩, hsame⟩ := h5
  have hF := H.sub (n := 2456) (by omega)
  have hR := H.rsp
  have push : ∀ x ≤ 2456, slot mb 2456 (2456 - x) = rspOf mb - BitVec.ofNat 64 x := fun x hx ↦ by
    have hx' := H.sub (n := x) (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [slot, toNat_add_ofNat _ _ (by omega), hF, hx']
    omega
  have hws : ∀ {o x : Nat} {r : Reg64}, (r, rspOf mb - BitVec.ofNat 64 x) ∈ pushed mb → o = 2456 - x → x ≤ 2456 → WordAt st5.data.dmem ((frameReg mb 2456 64).1 + BitVec.ofNat 64 (o + 8)) 8 (reg mb r).toNat := fun hm e hx ↦ by
    rw [frame_slot, e, push _ hx]
    exact hk.saved _ hm
  have hra : Mapped st5.data.dmem (rspOf mb) 8 := fun i hi ↦ hk.stk_map H (H.stkR.mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega))
  obtain ⟨v, hv⟩ : ∃ v : BitVec 64, WordAt st5.data.dmem (rspOf mb) 8 v.toNat := ⟨BitVec.ofNat 64 (wordOf st5.data.dmem (rspOf mb) 8), hra, (ofNat_lt (wordOf_lt_pow _ _ 8)).symm⟩
  have hret : retOf mb = Int64.ofBitVec v := by
    rw [← hk.ret]
    exact ProverAsm.Runtime.LibcWitness.retOf_word (m := { st5.data with regs := mb.regs }) hv
  let vs : List (BitVec 64) := [reg mb .rbx, reg mb .r12, reg mb .r13, reg mb .r14, reg mb .r15, reg mb .rbp, v]
  refine walk (K := outBlocks c z Fs Cs pv s) (vs := vs) H hA hg hp hS (A := atR) rfl hk wR hpc5 (fun p hp' ↦ by cases hp') (fun w hw'' ↦ ?_) ⟨trivial, trivial⟩ ⟨fun st' hl _ ↦ ?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw''
    rcases hw'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, hws (o := 2408) (x := 48) (r := .rbx) (by simp [pushed]) rfl (by decide)⟩
    · exact ⟨rfl, hws (o := 2416) (x := 40) (r := .r12) (by simp [pushed]) rfl (by decide)⟩
    · exact ⟨rfl, hws (o := 2424) (x := 32) (r := .r13) (by simp [pushed]) rfl (by decide)⟩
    · exact ⟨rfl, hws (o := 2432) (x := 24) (r := .r14) (by simp [pushed]) rfl (by decide)⟩
    · exact ⟨rfl, hws (o := 2440) (x := 16) (r := .r15) (by simp [pushed]) rfl (by decide)⟩
    · exact ⟨rfl, hws (o := 2448) (x := 8) (r := .rbp) (by simp [pushed]) rfl (by decide)⟩
    · refine ⟨rfl, ?_⟩
      show WordAt _ ((frameReg mb 2456 64).1 + BitVec.ofNat 64 (2456 + 8)) 8 v.toNat
      have := push 0 (by decide)
      rw [frame_slot, show (2456 : Nat) = 2456 - 0 from rfl, this, show rspOf mb - BitVec.ofNat 64 0 = rspOf mb from BitVec.sub_zero _]
      exact hv
  have hfm := frameReg_map H hA hk (F := 2456) hS
  have hwf : (atR.envAt k (ghosts mb 2456 (vals vs)) st5.data).WFRo := tmpl_wf (rs := [(gotAddr "free", 8)]) H hA (F := 2456) hS hfm rfl (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H hg hk free_sym) (List.pairwise_singleton _ _)
  have same : ∀ q, st'.data.dmem.get? q = st5.data.dmem.get? q := fun q ↦ hl.1.sameOutside_within hwf (show writesWithin wR.S0 [] = true by decide +kernel) q fun ⟨_, hp', _⟩ ↦ by cases hp'
  have rg : ∀ {r : Reg64} {x : Sym}, wR.S0.reg r = some x → reg st'.data r = x.eval (atR.envAt k (ghosts mb 2456 (vals vs)) st5.data) := fun h ↦ tmpl_reg (st := st5) hl h
  have hsame5 : SameOutside st5.data.dmem st'.data.dmem fun _ ↦ False := fun q _ ↦ same q
  have hkept5 : Kept st5.data.dmem st'.data.dmem := fun q hq ↦ by rw [same q]; exact hq
  have hKown : ∀ b ∈ outBlocks c z Fs Cs pv s, b ∈ own := hm
  have inK : ∀ {b}, b ∈ psBlocks c pv ∨ b ∈ vb 24 z ∨ b ∈ formBlocks Fs 3 ∨ b ∈ Cs.blocks (busProofOf c.a s).claims → b ∈ outBlocks c z Fs Cs pv s := fun {b} hx ↦ by
    rcases hx with hx | hx | hx | hx
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))
    · exact List.mem_append_left _ (List.mem_append_right _ hx)
    · exact List.mem_append_right _ hx
  have hho : ∀ b ∈ c.a.ps.heap.blocks, b ∈ c.a.ps.proofBlock ∨ b ∈ own := psBlocks_or fun b hb ↦ hKown b (inK (.inl hb))
  have hDb := (run_taken H.live hk hho).keep hkept5 hsame5 (fun _ hx ↦ hx.elim) (fun _ _ _ _ hx ↦ hx) fun _ _ hx ↦ hx
  have hK0 : KeptOff (CallRel c.σ c.T c.sc [] c.m0.dmem) c.m0.dmem mb.dmem := fun q _ hq ↦ by rw [hmbd]; exact hd2 q hq
  have hD : DispatchRt c.rt c.σ σ' c.pool c.wp c.cell c.T c.sc c.a.ps.proofBlock lines c.m0 st'.data := hD0.trans hDb hK0 ⟨H0.rt.2.1, H0.rt.2.2.1, H0.rt.2.2.2.2.1⟩ H0.ready fun _ hx ↦ absurd hx List.not_mem_nil
  -- From the state with the result in place to the end.
  have hout : OwnSame (outBlocks c z Fs Cs pv s) m1.dmem st'.data.dmem := fun b hb q hq ↦ (same q).trans (hsame.own b hb q hq)
  have hres : Eqs m1.dmem st'.data.dmem (reg c.m0 .rdi) 120 := fun i hi ↦ by
    have hq : InRange (reg c.m0 .rdi) 120 (reg c.m0 .rdi + BitVec.ofNat 64 i) := inRange_lt' hi
    have hst := still_onto (run_onto H0 hI hd1 hd2) hd2 (hI _ hq).still
    rw [← hmb] at hst
    refine (same _).trans (hsame.still _ hst fun hx ↦ (hI _ hq).stack ?_)
    unfold scratchRet at hx ⊢
    rwa [hrsp] at hx
  have ores : ∀ {o n : Nat}, o + n ≤ 120 → Eqs m1.dmem st'.data.dmem (off (reg c.m0 .rdi) o) n := fun h ↦ hres.sub h
  have hown : ∀ b ∈ pv.block 1 ++ vb 24 z ++ formBlocks Fs 3 ++ Cs.blocks (busProofOf c.a s).claims, b ∈ outBlocks c z Fs Cs pv s := fun b hb ↦ by
    simp only [List.append_assoc, List.mem_append] at hb
    exact inK (hb.imp_left (psBlocks_proof b))
  have hperm : (outBlocks c z Fs Cs pv s).Perm (psRest c ++ (pv.block 1 ++ vb 24 z ++ formBlocks Fs 3 ++ Cs.blocks (busProofOf c.a s).claims)) := by
    unfold outBlocks
    rw [psBlocks_eq]
    refine List.perm_iff_count.mpr fun b ↦ ?_
    simp only [List.count_append]
    omega
  obtain ⟨-, n7, n8⟩ := List.nodup_append.mp (hperm.nodup_iff.mp n5)
  obtain ⟨σ1, hsent⟩ := hgv.sent
  refine .done _ ⟨σ', ⟨(hl.2.2.trans hret.symm).trans hrt, (rg (r := .rsp) (x := .ptr 0 2472) (by decide +kernel)).trans ?_, hl.1.df.trans hk.df, fun r hr ↦ ?_, ⟨lines, hD, fun b hb ↦ hk.offLines b (hKown b (hown b hb))⟩,
      hk.inTask.of_agree fun i _ ↦ same _, fun q h1 h2 ↦ ?_, fun q hq ↦ ?_, fun q hq hx ↦ ?_, fun b hb hl' ↦ ?_, ownOk_of H0 (m := st5.data) hk.la (fun b hb ↦ hk.own.live b (hKown b (hown b hb))) n7 fun b hb q hq ↦ ?_⟩, ?_, hwk,
    hgv.claims.keep (hres.mono (by omega)) hout fun b hb ↦ inK (.inr (.inr (.inr hb))), ⟨hgv.point.1.keep (ores (by omega)), (Eqs.ofOwn hout (held_vb (fun b hb ↦ inK (.inr (.inl hb))) hgv.point.1.le)).es hgv.point.2⟩,
    fun l hl ↦ (hgv.forms l hl).keep (ores (by omega)) hout fun b hb ↦ inK (.inr (.inr (.inl (formBlocks_mem hl b hb))))⟩
  · show rspOf mb - BitVec.ofNat 64 2464 + BitVec.ofNat 64 2472 = _
    rw [hrsp, show (2472 : Nat) = 2464 + 8 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  · rw [← hregs]
    cases r <;> try exact absurd hr (by decide)
    · exact rg (r := .rbx) (x := .var 19) (by decide +kernel)
    · exact rg (r := .rbp) (x := .var 24) (by decide +kernel)
    · exact rg (r := .r12) (x := .var 20) (by decide +kernel)
    · exact rg (r := .r13) (x := .var 21) (by decide +kernel)
    · exact rg (r := .r14) (x := .var 22) (by decide +kernel)
    · exact rg (r := .r15) (x := .var 23) (by decide +kernel)
  · rw [same q]
    exact hsame.hole q h1 (hole q h1 h2)
  · have hx : ¬ InRange (reg c.m0 .rdi) 120 q := fun hx ↦ hq (.inr (.inr ⟨_, List.mem_cons_self, hx⟩))
    refine ((same q).trans (hk.mem q fun hy ↦ hq ?_)).trans (by rw [hmbd]; exact hd1 q hx)
    rw [hmb] at hy
    exact hy.imp (dispatchMem_onto (run_onto H0 hI hd1 hd2) hd2) fun hy ↦ hy.imp_right fun ⟨r, hr, hin⟩ ↦ ⟨r, List.mem_cons_of_mem _ hr, hin⟩
  · rw [same q]
    refine kept_taken hk hho q (fun hy ↦ hq (hy.imp_left fun hy ↦ ?_)) (by rw [hmbd]; exact hd2 q hx)
    rw [hmbd] at hy
    exact hy.imp_right (Or.imp_left (isNone_back hd2))
  · refine (hk.old b (hKown b (hown b hb)) hl').imp_left fun hx ↦ ?_
    rw [heapBlocks_eq] at hx
    exact (List.mem_append.mp hx).resolve_right fun hx ↦ n8 b hx b hb rfl
  · refine (hk.own_src (hKown b (hown b hb)) hq).imp_left fun hy ↦ ?_
    rw [hmbd] at hy
    exact hy.imp_right (Or.imp_left (isNone_back hd2))
  · exact hsent.keep (fun b hb _ ↦ hk.own.live b (hKown b (inK (.inl hb)))) (fun q hq ↦ (same q).trans (hsame.ps q hq)) (hout.sub fun b hb ↦ inK (.inl hb))

/-! ## The whole stretch -/

/-- **From the return of the last `send` to the function's** (directives 5925 to 5980). -/
theorem return_step (hB0 : FreeSpec c.rt Sr) (hSr : Sr + 2464 ≤ c.S) (hp : Placed balanceCode k) (hE : AtEntry c) {σ' : RtState} {wb sb : BitVec 64} (h : AtSent c F z Fs Cs wb sb pv s sp bytes σ' lines st.data)
    (hpc : st.pc = Host.addrOf (k + 5925)) : Eventually (step1 Host.exe) (fun st' ↦ ∃ σ'', AtReturn c z Fs Cs pv s sp bytes σ'' st') st := by
  have H := hE.home
  have hA := hE.args
  have hg := hE.argGot
  have hS : 2464 ≤ c.S := by omega
  have hk := h.body.call
  have hlay : ∀ l, vb 8 (F.offs l, (sideBlks c.a l).length) = layBlock c F l := fun _ ↦ rfl
  have hperm : (psBlocks c pv ++ (F.blocks c.a ++ vb 24 z ++ formBlocks Fs 3 ++ Cs.blocks (busProofOf c.a s).claims ++ [(wb, 24), (sb, 24)])).Perm
      ((wb, 24) :: ((sb, 24) :: ((F.cw, 384) :: lateBlocks c F)) ++ outBlocks c z Fs Cs pv s) := by
    have e : F.blocks c.a = (F.cw, 384) :: (F.w, 384) :: (F.pub, 256) :: (layBlock c F 0 ++ (layBlock c F 1 ++ layBlock c F 2)) := by
      simp only [Fix.blocks, Fix.blocks0, hlay, show List.range 3 = [0, 1, 2] from rfl, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append]
    rw [e]
    unfold outBlocks lateBlocks
    refine List.perm_iff_count.mpr fun b ↦ ?_
    simp only [List.count_append, List.count_cons, List.cons_append, List.count_nil]
    omega
  have hn := hperm.nodup_iff.mp (ProverAsm.Whir.Open.own_nodup hk)
  have h0 : Left' c.m0 lines (outBlocks c z Fs Cs pv s) ((wb, 24) :: ((sb, 24) :: ((F.cw, 384) :: lateBlocks c F))) st.data st.data := ⟨⟨σ', _, hk, fun b hb ↦ hperm.mem_iff.mpr hb⟩, .refl⟩
  have keyW : ∀ {R m}, Left' c.m0 lines (outBlocks c z Fs Cs pv s) R st.data m → ∀ {o v : Nat}, o + 8 ≤ 2528 → FW c st.data o v → FW c m o v := fun {_ _} h {_ _} ho hx ↦ h.2.word ho hx
  have one : (BitVec.ofNat 64 1).toNat = 1 := rfl
  -- The weights' table.
  refine (free_or_skip (vs := [wb, reg st.data .r14, BitVec.ofNat 64 1]) (n := 1) (b := (wb, 24)) H hA hg hp hS hB0 hSr hn h0 (A := atW) rfl wW hpc (fun p hp' ↦ ?_) (fun w hw ↦ ?_) one (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (dv := .var 19) (by decide +kernel) rfl [(.r14, .var 20)] fun p hp' ↦ ?_).bind fun st1 ⟨hpc1, h1, r1⟩ ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact h.r13
    · rfl
  · rw [List.mem_singleton.mp hw]
    exact ⟨rfl, word_in (F := 2456) (n := 64) h.weightsCap one⟩
  · rw [List.mem_singleton.mp hp']
    exact ⟨rfl, by decide +kernel, by decide +kernel⟩
  have r1 : reg st1.data .r14 = reg st.data .r14 := r1 _ (List.mem_singleton_self _)
  have n1 := (List.nodup_cons.mp hn).2
  -- The slots' table.
  have hand : ∀ x : BitVec 64, (BinOp.apply .and .W64 x x).toNat = x.toNat := fun x ↦ by
    show (BitVec.setWidth 64 (BitVec.setWidth 64 x &&& BitVec.setWidth 64 x)).toNat = _
    rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.and_self]
  refine (free_or_skip (vs := [reg st1.data .r14, sb]) (n := 1) (b := (sb, 24)) H hA hg hp hS hB0 hSr n1 h1 (A := atS) rfl wS hpc1 (fun p hp' ↦ ?_) (fun w hw ↦ ?_) ((hand _).trans (r1 ▸ h.r14)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (dv := .var 20) (by decide +kernel) rfl [] fun p hp' ↦ by cases hp').bind fun st2 ⟨hpc2, h2, _⟩ ↦ ?_
  · rw [List.mem_singleton.mp hp']
    rfl
  · rw [List.mem_singleton.mp hw]
    exact ⟨rfl, word_in (F := 2456) (n := 64) (x := sb) (keyW h1 (by omega) h.slots) rfl⟩
  have n2 := (List.nodup_cons.mp n1).2
  -- The moves, then the rest.
  have hfr : ∀ {o n : Nat}, o + n ≤ 2528 → Eqs st.data.dmem st2.data.dmem (bf c.m0 o) n := fun ho ↦ Eqs.ofFrame h2.2.fr rfl ho
  have inK : ∀ {b}, b ∈ psBlocks c pv ∨ b ∈ vb 24 z ∨ b ∈ formBlocks Fs 3 ∨ b ∈ Cs.blocks (busProofOf c.a s).claims → b ∈ outBlocks c z Fs Cs pv s := fun {b} hx ↦ by
    rcases hx with hx | hx | hx | hx
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))
    · exact List.mem_append_left _ (List.mem_append_right _ hx)
    · exact List.mem_append_right _ hx
  have offs : ∀ l < 3, FW c st.data (1296 + 32 * l) (sideBlks c.a l).length ∧ FW c st.data (1304 + 32 * l) (F.offs l).toNat := fun l hl ↦ by
    obtain ⟨o1, o2, -⟩ := (h.words0.offs l hl).1.words
    rw [bf_off, show 1296 + 32 * l + 8 = 1304 + 32 * l by omega] at o2
    exact ⟨o1, o2⟩
  have hw : MoveWords c F z Fs Cs s st2.data := ⟨⟨keyW h2 (by omega) h.wPtr, fun l hl ↦ ⟨keyW h2 (by omega) (offs l hl).1, keyW h2 (by omega) (offs l hl).2⟩, keyW h2 (by omega) h.words0.pub⟩, keyW h2 (by omega) h.words0.out,
    keyW h2 (by omega) h.cwPtr, ⟨h.point.1.keep (hfr (by omega)), (Eqs.ofOwn h2.2.own (held_vb (fun b hb ↦ inK (.inr (.inl hb))) h.point.1.le)).es h.point.2⟩,
    h.claims.keep (hfr (by omega)) h2.2.own fun b hb ↦ inK (.inr (.inr (.inr hb))), fun l hl ↦ (h.forms l hl).keep (hfr (by omega)) h2.2.own fun b hb ↦ inK (.inr (.inr (.inl (formBlocks_mem hl b hb))))⟩
  refine (move_step hB0 hSr hp hE n2 h2 (fun q g1 g2 ↦ h2.2.hole q g1 (h.body.hole q g1 g2)) hw (h.sent.keep (fun _ _ h ↦ h) h2.2.ps (h2.2.own.sub fun b hb ↦ inK (.inl hb))) hpc2).bind
    fun st3 ⟨d, m2, hd1, hd2, hole, late, given, hpc3, h3, hbx⟩ ↦ end_step hB0 hSr hp hE hd1 hd2 (List.nodup_cons.mp n2).2 hole late given h.walked h3 hbx hpc3

/-- **The check that a slot is left** (directives 5907 and 5908), which holds. -/
theorem check_step (hS : 2464 ≤ c.S) (hp : Placed balanceCode k) (hE : AtEntry c) {σ' : RtState} {wb sb : BitVec 64} {ws ss : Array E} (h : AtFolded c F z Fs Cs wb sb pv s ws ss sp bytes σ' lines st.data)
    (hpc : st.pc = Host.addrOf (k + 5907)) : Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 5909) ∧ AtFolded c F z Fs Cs wb sb pv s ws ss sp bytes σ' lines st'.data) st := by
  have H := hE.home
  have hb := h.share.body
  have hk := hb.call
  have hs1 : ss.size = 1 := h.share.size.2
  have hg := hE.argGot
  let vs : List (BitVec 64) := [reg st.data .rbp, reg st.data .r13, reg st.data .r14]
  refine walk (K := []) (vs := vs) H hE.args hg hp hS (A := atT) rfl hk wT hpc (fun p hp' ↦ ?_) (fun w hw ↦ by cases hw) ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl _ ↦ ?_, fun st1 hl _ ↦ ?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl <;> rfl
  · exfalso
    have h0 := eq_zero hl.2.1.1
    have h0 := of_decide_eq_true h0.symm
    have hand : (BinOp.apply .and .W64 (reg st.data .rbp) (reg st.data .rbp)).toNat = (reg st.data .rbp).toNat := by
      show (BitVec.setWidth 64 (BitVec.setWidth 64 _ &&& BitVec.setWidth 64 _)).toNat = _
      rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.and_self]
    have h1 := hand.symm.trans h0
    rw [h.rbp, hs1] at h1
    exact absurd h1 (by decide)
  · have hfm := frameReg_map H hE.args hk (F := 2456) hS
    have hwf : (atT.envAt k (ghosts c.m0 2456 (vals vs)) st.data).WFRo := tmpl_wf (rs := [(gotAddr "free", 8)]) H hE.args (F := 2456) hS hfm rfl (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H hg hk free_sym)
      (List.pairwise_singleton _ _)
    have same : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q ↦ hl.1.sameOutside_within hwf (show writesWithin wT.S0 [] = true by decide +kernel) q fun ⟨_, hp', _⟩ ↦ by cases hp'
    have rg : ∀ {r : Reg64} {x : Sym}, wT.S0.reg r = some x → reg st1.data r = x.eval (atT.envAt k (ghosts c.m0 2456 (vals vs)) st.data) := fun h ↦ tmpl_reg (st := st) hl h
    have hrsp : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 (2456 + 0) := (rg (r := .rsp) (x := .ptr 0 8) (by decide +kernel)).trans (body_rsp 2456).symm
    have hb1 := hb.walk (W := fun _ ↦ False) (δ' := 0) hE (by omega) hrsp hl.1.df (fun q hq ↦ by rw [same q]; exact hq) (fun q _ ↦ same q) fun _ hx ↦ hx.elim
    have eqs : ∀ {a n}, Eqs st.data.dmem st1.data.dmem a n := fun _ _ ↦ same _
    have stay : ∀ bs, Stay c [] bs st.data st1.data := fun _ ↦ ⟨fun _ _ _ ↦ same _, fun _ _ _ _ ↦ same _⟩
    have ho : ∀ bs, OwnSame bs st.data.dmem st1.data.dmem := fun _ _ _ _ _ ↦ same _
    exact .done _ ⟨hl.2.2, ⟨⟨hb1, h.share.sent.keep (fun _ _ h ↦ h) (fun q _ ↦ same q) (ho _), h.share.walked, h.share.size, h.share.words0.keep hE hb hb1 (stay (F.blocks0 c.a)) rfl fun _ hx ↦ hx, eqs.wordAt h.share.wPtr, eqs.wordAt h.share.cwPtr,
      ⟨h.share.point.1.keep eqs, eqs.es h.share.point.2⟩, h.share.claims.keep eqs (ho _) fun _ hx ↦ hx, fun l hl ↦ (h.share.forms l hl).keep eqs (ho _) fun _ hx ↦ hx, eqs.es h.share.weights, eqs.es h.share.slots⟩,
      (rg (r := .r13) (x := .var 20) (by decide +kernel)).trans h.r13, by rw [rg (r := .r14) (x := .var 21) (by decide +kernel)]; exact h.r14, by rw [rg (r := .rbp) (x := .var 19) (by decide +kernel)]; exact h.rbp,
      eqs.wordAt h.weightsCap, eqs.wordAt h.slots⟩⟩

/-- **From the end of the share's loop to the function's return** (directives 5907 to 5980), or a refused allocation. `s0` is the entry of `prove_balance`, `k` its code's place. -/
theorem folded_step {S0 Sw : Nat} {offS : Nat} {s0 : MachineState} (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hp : Placed balanceCode k) (hS : busStack S0 ≤ c.S) (hE : AtEntry c) {σ' : RtState} {wb sb : BitVec 64} {ws ss : Array E}
    (h : AtFolded c F z Fs Cs wb sb pv s ws ss sp bytes σ' lines st.data) (hpc : st.pc = Host.addrOf (k + 5907)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ pv' sp' bytes' σ'', AtReturn c z Fs Cs pv' s sp' bytes' σ'' st') ∨ BalanceRefused k s0 st') st := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hfree, -⟩ := hB.contracts.1
  refine (eventually_reaches (check_step (by omega) hp hE h hpc)).bind fun st1 ⟨⟨hpc1, h1⟩, hr1⟩ ↦ ?_
  refine (last_send hB hp hS hE h1 (Nat.lt_of_lt_of_le (hE.short_share (r := 4) le_rfl h.share.walked) (by decide)) hpc1 (hr.trans hr1)).bind fun st2 h2 ↦ ?_
  rcases h2 with ⟨hpc2, pv', sp', bytes', σ'', h2⟩ | h2
  · exact (return_step hfree (by omega) hp hE h2 hpc2).mono fun st' ⟨σ3, h3⟩ ↦ .inl ⟨pv', sp', bytes', σ3, h3⟩
  · exact .done _ (.inr h2)

#guard_axioms return_step
#guard_axioms folded_step

end

end

end ProverAsm.Bus.X64.Balance.CutState
