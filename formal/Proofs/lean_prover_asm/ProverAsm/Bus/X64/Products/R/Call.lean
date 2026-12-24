module

public import ProverAsm.Bus.X64.Products.Q.Inv

/-!
# `PR` across a runtime call

`PR.rtCall`: `PR` at the runtime's state `σ` (`PRRt`) across a runtime call (`RtPost`, from `σ` to
`σ'`, the caller giving it `G`) that keeps the live blocks, `G` missing them, the arguments, the
round constants and the pool's bytes; as `Q.PQ.rtCall` for `PQ`.
-/

namespace ProverAsm.Bus.X64.Products.R

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile

@[expose] public section

/-- `PR`'s runtime at `σ`: `PR.rt`'s body. -/
def PRRt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (a : ProductsArgs) (bytes : List UInt8) (held : Sponge)
    (X : RtState → (Nat → BitVec 64) → MachineData → Prop) (σ : RtState) (g : Nat → BitVec 64)
    (d : MachineData) (L : Option Nat := none) : Prop :=
  RtAtM rt σ0 m0 T sc.lines (freedB a) σ d ∧
    (∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → b ∈ σ.live) ∧
    PoolNow σ0 m0 σ T pool wp cell sc (freedB a) d.dmem ∧
    (∀ t : Fin 3, E.CloneOk σ0 m0 σ d (g (E.blkG t)) (a.leaves t).ones) ∧
    PsAt S σ0 m0 T sc a σ (reg m0 .rdx) held bytes d ∧
    (∀ t : Fin 3, ∃ ls, LayersAt σ0 m0 T sc.lines a σ d (g (120 + 3 * t.val)) (g (121 + 3 * t.val))
      (g (122 + 3 * t.val)) ls ∧ LayersUpTo L a.D (a.P t) ls) ∧
    X σ g d

end

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **What a runtime call that keeps the live blocks writes** (`RtPost`'s write set, the runtime at
`σ`, `G` missing the live blocks, the arguments, the round constants and the pool's bytes) misses
the proof's header, the layers' words and the workers' `SCRATCH` cells' words: the facts
`apartFrame` and `CallBlk.frame` take. -/
theorem rtCall_misses (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {held : Sponge} {bytes : List UInt8} {X : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {d1 : MachineData} (hl : LocOk m0 (g 24)) (hd : rspOf d1 = g 24 - 8#64)
    {G : BitVec 64 → Prop} {σ : RtState} {L : Option Nat}
    (hσ : PRRt rt S σ0 m0 T pool wp cell sc a bytes held X σ g d1 L)
    (hGl : ∀ x, G x → ¬InRegions σ.live x)
    (hGa : ∀ x, G x → ¬InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) x)
    (hGp : ∀ x, G x → ¬PoolFoot T pool wp cell sc x) :
    let W := fun x => σ.own x ∨ scratch d1 Sr x ∨ G x ∨ (d1.dmem.get? x).isNone
    (∀ i < 16, ¬W (reg m0 .rdx + BitVec.ofNat 64 (240 + i))) ∧
    (∀ t : Fin 3, ∀ j < (g (122 + 3 * t.val)).toNat, ∀ i < 16,
      ¬W (off (g (121 + 3 * t.val)) (24 * j) + BitVec.ofNat 64 i)) ∧
    (∀ i < T, ∀ o, 8 ≤ o → o < 24 → ¬W (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 o)) := by
  intro W
  obtain ⟨hrt, -, hpool, -, hpsAt, hly, -⟩ := hσ
  have hla := hrt.2.1.1
  have hstk : ∀ y, scratch d1 Sr y → scratchRet m0 S y := fun y hy =>
    (callee_stack hpre hSr hl hd (Nat.lt_of_lt_of_le hy (Nat.le_add_right _ _))).1
  have hR : ∀ x, W x → RtFoot σ Sr d1 x ∨ G x := fun x hx => by
    rcases hx with hx | hx | hx | hx
    · exact .inl (.inl hx)
    · exact .inl (.inr (.inl hx))
    · exact .inr hx
    · exact .inl (.inr (.inr hx))
  refine ⟨fun i hi hx => ?_, fun t j hj i hi hx => ?_, fun i hi o _ ho hx => ?_⟩
  · have hxr : InRange (reg m0 .rdx) 288 (reg m0 .rdx + BitVec.ofNat 64 (240 + i)) :=
      inRange_add_self (by omega)
    have hps : InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)])
        (reg m0 .rdx + BitVec.ofNat 64 (240 + i)) := ⟨_, List.mem_append_left _ ps_mem, hxr⟩
    rcases hR _ hx with (hx | hx | hx) | hx
    · exact psRc_not_own hpre hrt (.inl hxr) hx
    · exact regionsRc_not_stack hpre hps (hstk _ hx)
    · obtain ⟨pv, hP, -, -⟩ := hpsAt
      have hm := ProverAsm.Transcript.X64Tier.ProverStateAt.mapped hP _ (List.mem_cons_self ..) (240 + i)
        (show 240 + i < 288 by omega)
      rw [Option.isNone_iff_eq_none.mp hx] at hm
      cases hm
    · exact hGa _ hx hps
  · obtain ⟨ls, ⟨hlen, hc, hlv, hnew, -⟩, -⟩ := hly t
    have hi' : 24 * j + i < 24 * (g (120 + 3 * t.val)).toNat := by omega
    rw [off, addr_add] at hx
    rcases hR _ hx with hx | hx
    · exact blk_not_foot hpre hSr hl hd hla hlv (hnew.mono fun _ => taken_freed) hi' hx
    · exact hGl _ hx ⟨_, hlv, inRange_add_self hi'⟩
  · have hc : InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes
        (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 o) :=
      inRange_add_self (Nat.lt_of_lt_of_le ho (by decide))
    rcases hR _ hx with hx | hx
    · obtain ⟨_, hpr, _⟩ := hpool
      exact foot_not_pool hpre hSr hl hd hrt hpr (.inr (.inr (.inr (.inr ⟨i, hi, hc⟩)))) hx
    · exact hGp _ hx (.inr (.inr (.inr (.inr ⟨i, hi, hc⟩))))

/-- **`PR` across a runtime call that keeps the live blocks**, entered at `d1` from the local area's
base (RSP `g 24 - 8`, `Sr` bytes of stack), to `d2` under ghosts `g'` that keep `PR`'s: the runtime
at `σ` (`PRRt`) to `σ'`, `G` missing the live blocks, the arguments, the round constants and the
pool's bytes; the blocks the call hands out off the stack; `X'` after it. -/
theorem PR.rtCall (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {k : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {d1 d2 : MachineData} {L : Option Nat} (h : PR rt S σ0 m0 T pool wp cell dtpoff sc a k sp bytes held g d1 X L)
    (hd : rspOf d1 = g 24 - 8#64) (hb : Base m0 g' d2)
    (hg : ∀ j, (j = 26 ∨ j = taskG ∨ (∃ t, j = E.blkG t) ∨ (120 ≤ j ∧ j < 129) ∨ (420 ≤ j ∧ j < 427)) → g' j = g j)
    {G : BitVec 64 → Prop} {σ σ' : RtState} (hσ : PRRt rt S σ0 m0 T pool wp cell sc a bytes held X σ g d1 L)
    (hpost : RtPost rt Sr σ σ' G d1 d2) (hkl : KeepsLive σ σ') (hGl : ∀ x, G x → ¬InRegions σ.live x)
    (hrt' : RtAtM rt σ0 m0 T sc.lines (freedB a) σ' d2) (hx' : X' σ' g' d2)
    (hGa : ∀ x, G x → ¬InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) x)
    (hGp : ∀ x, G x → ¬PoolFoot T pool wp cell sc x) :
    PR rt S σ0 m0 T pool wp cell dtpoff sc a k sp bytes held g' d2 X' L := by
  have hl := h.base.loc
  obtain ⟨hhdr, hlay, hcell⟩ := rtCall_misses hpre hSr hl hd hσ hGl hGa hGp
  obtain ⟨hrt, hlive, hpool, hcl, hpsAt, hly, -⟩ := hσ
  have hla := hrt.2.1.1
  have hstk : ∀ y, scratch d1 Sr y → scratchRet m0 S y := fun y hy =>
    (callee_stack hpre hSr hl hd (Nat.lt_of_lt_of_le hy (Nat.le_add_right _ _))).1
  obtain ⟨hpa, hca⟩ := Q.apartFrame h.proofApart h.callApart
    (fun j hj => hg j (hj.elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inr (.inr (.inl h)))))
    hpost.2.2.2.1 hhdr hlay hcell
  refine ⟨hb, by rw [hg 26 (.inl rfl)]; exact h.D, h.D64, by rw [hg taskG (.inr (.inl rfl))]; exact h.task,
    h.ones.keep fun j h1 h2 => hg j (.inr (.inr (.inr (.inr ⟨h1, h2⟩)))), h.rest, hpa, hca, σ', hrt',
    fun b hb0 h1 h2 => hkl b (hlive b hb0 h1 h2),
    PoolNow.rtCall hpre hSr hl hd hrt hpool hpost (F := fun _ => True) (fun b hb _ => hkl b hb)
      (fun _ _ _ _ _ => trivial) hGp, fun t => ?_,
    PsAt.rtCall hpre hSr hl hd hpsAt hrt hpost hkl fun x hx => ⟨hGa x hx, hGl x hx⟩, fun t => ?_, hx'⟩
  · rw [hg _ (.inr (.inr (.inl ⟨t, rfl⟩)))]
    refine (hcl t).keepF hpost.1.2 hpost.2.2.2.1 (fun hn hlv i hi hx => ?_)
      (fun hn hlv => hkl _ hlv) hpost.2.2.1.1
    rcases hcl t with h0 | ⟨-, -, ⟨hmp, -, hbn⟩, -⟩
    · exact hn h0.1
    rcases hx with hx | hx | hx | hx
    · exact hla.1 _ hlv i hi hx
    · exact new_not_stack hpre (hbn i hi).1 (hstk _ hx)
    · exact hGl _ hx ⟨_, hlv, inRange_add_self hi⟩
    · have hm := hmp i hi
      rw [Option.isNone_iff_eq_none.mp hx] at hm
      cases hm
  · have ht := t.isLt
    rw [hg _ (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))),
      hg (121 + 3 * t.val) (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))),
      hg (122 + 3 * t.val) (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩))))]
    obtain ⟨ls, hl', hof⟩ := hly t
    exact ⟨ls, LayersAt.rtCall hpre hSr hl hd hl' hla hpost hkl hGl, hof⟩

end

end

end ProverAsm.Bus.X64.Products.R
