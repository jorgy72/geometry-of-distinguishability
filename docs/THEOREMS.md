# Named Lean results

All 266 links are generated from declaration locations reported by Lean.
These are selected theorems, including supporting lemmas. See [scope and assumptions](EVIDENCE.md).
To regenerate after a source edit, run `python3 scripts/formal.py --write-index`.

- [`Distinguishability`](#distinguishability) · What a histogram cannot decide (1)
- [`Diamonds`](#diamonds) · Two graphs on eleven vertices (7)
- [`Twenty`](#twenty) · Exact identification costs (21)
- [`Timing`](#timing) · Sequential choices and losses (16)
- [`Prices`](#prices) · Lower bounds on the price of matching (6)
- [`Twin`](#twin) · Signed constructions (4)
- [`Simple`](#simple) · Families of binary experiments (14)
- [`Robust`](#robust) · Adaptive and fixed tests with ambiguity (4)
- [`Incomplete`](#incomplete) · Incomplete observations (8)
- [`Marked`](#marked) · Recoloring and marked trajectories (8)
- [`SumDial`](#sumdial) · Representations, growth and delayed changes (56)
- [`Dials`](#dials) · Contraction, clocks and settings (21)
- [`Duplex`](#duplex) · Encoding and decoding using recurrent histories (21)
- [`Mirror`](#mirror) · Calibration and interleaving (38)
- [`Coedit`](#coedit) · Two edits and paired menus (41)

## Distinguishability

What a histogram cannot decide

- [`Distinguishability.noHistogramRule`](../Challenge.lean#L34-L42)

## Diamonds

Two graphs on eleven vertices

- [`Diamonds.of_sweep`](../Geometry/Diamonds.lean#L19-L32)
- [`Diamonds.allmatched`](../Geometry/Diamonds.lean#L67-L67)
- [`Diamonds.facts`](../Geometry/DiamondResult.lean#L15-L20)
- [`Diamonds.sameHistogram`](../Geometry/DiamondResult.lean#L25-L41)
- [`Diamonds.positive`](../Geometry/DiamondResult.lean#L72-L81)
- [`Diamonds.negative`](../Geometry/DiamondResult.lean#L89-L105)
- [`Diamonds.separation`](../Geometry/DiamondResult.lean#L107-L110)

## Twenty

Exact identification costs

- [`Twenty.design_exists`](../Geometry/Menus.lean#L50-L65)
- [`Twenty.cancellation`](../Geometry/Cancellation.lean#L66-L82)
- [`Twenty.change_both`](../Geometry/Channels.lean#L217-L220)
- [`Twenty.rows`](../Geometry/RowLaw.lean#L107-L107)
- [`Twenty.columns`](../Geometry/ColumnLaw.lean#L69-L70)
- [`Twenty.simple`](../Geometry/Simplicity.lean#L60-L74)
- [`Twenty.balanced`](../Geometry/ColumnLaw.lean#L94-L104)
- [`Twenty.easy`](../Geometry/Plans.lean#L108-L112)
- [`Twenty.easy_min`](../Geometry/Plans.lean#L114-L118)
- [`Twenty.difficult`](../Geometry/ThinPanel.lean#L131-L136)
- [`Twenty.difficult_min`](../Geometry/Survival.lean#L67-L69)
- [`Twenty.panel_a`](../Geometry/Panels.lean#L99-L112)
- [`Twenty.panel_b`](../Geometry/Panels.lean#L114-L121)
- [`Twenty.min_panel_a`](../Geometry/Floor.lean#L88-L96)
- [`Twenty.min_panel_b`](../Geometry/Floor.lean#L98-L106)
- [`Twenty.fits`](../Geometry/Admissible.lean#L48-L60)
- [`Twenty.twenty_upper`](../Geometry/Admissible.lean#L64-L68)
- [`Twenty.twenty_lower`](../Geometry/Scores.lean#L92-L97)
- [`Twenty.perfect`](../Geometry/Scores.lean#L104-L106)
- [`Twenty.specified`](../Geometry/Million.lean#L29-L38)
- [`Twenty.result`](../Geometry/Million.lean#L40-L44)

## Timing

Sequential choices and losses

- [`Timing.coverage`](../Geometry/TimingBase.lean#L24-L53)
- [`Timing.Curve.bridge`](../Geometry/Interpolate.lean#L72-L84)
- [`Timing.Curve.plan`](../Geometry/Checkpoints.lean#L23-L52)
- [`Timing.Table.three`](../Geometry/Detect.lean#L67-L87)
- [`Timing.Table.checkpoints`](../Geometry/Detect.lean#L91-L99)
- [`Timing.Sharp.necessary`](../Geometry/Attain.lean#L14-L31)
- [`Timing.Box.square_sharp`](../Geometry/Attain.lean#L99-L104)
- [`Timing.Triple.one_sharp`](../Geometry/Expose.lean#L69-L82)
- [`Timing.attain`](../Geometry/Expose.lean#L86-L105)
- [`Timing.Table.mixed`](../Geometry/EndpointGame.lean#L19-L56)
- [`Timing.Sharp.uniform`](../Geometry/EndpointGame.lean#L58-L82)
- [`Timing.Barrier.single`](../Geometry/OnePeak.lean#L17-L92)
- [`Timing.Curve.bend`](../Geometry/TimingCurve.lean#L29-L74)
- [`Timing.Curved.sum`](../Geometry/TimingCurve.lean#L92-L108)
- [`Timing.Curved.square`](../Geometry/TimingCurve.lean#L116-L130)
- [`Timing.Table.extremal`](../Geometry/TimingResult.lean#L12-L43)

## Prices

Lower bounds on the price of matching

- [`Prices.transfer`](../Geometry/Moments.lean#L66-L70)
- [`Prices.price`](../Geometry/Moments.lean#L107-L126)
- [`Prices.catalogue`](../Geometry/Moments.lean#L227-L245)
- [`Prices.core`](../Geometry/Trees.lean#L65-L95)
- [`Prices.peel`](../Geometry/Trees.lean#L121-L192)
- [`Prices.tree_price`](../Geometry/Trees.lean#L201-L245)

## Twin

Signed constructions

- [`Twin.signed_identity`](../Geometry/Signed.lean#L140-L154)
- [`Twin.all_three`](../Geometry/Laws.lean#L57-L76)
- [`Twin.family`](../Geometry/Examples.lean#L160-L167)
- [`Twin.sizes`](../Geometry/Examples.lean#L153-L157)

## Simple

Families of binary experiments

- [`Simple.make_codes`](../Geometry/Markers.lean#L91-L121)
- [`Simple.marked_distinct`](../Geometry/Markers.lean#L154-L169)
- [`Simple.complete_gap`](../Geometry/Atoms.lean#L83-L102)
- [`Simple.profile3`](../Geometry/Profiles.lean#L83-L92)
- [`Simple.balanced`](../Geometry/Pad.lean#L14-L26)
- [`Simple.rows`](../Geometry/Pad.lean#L28-L46)
- [`Simple.columns`](../Geometry/Pad.lean#L93-L120)
- [`Simple.different`](../Geometry/Unique.lean#L200-L220)
- [`Simple.depth`](../Geometry/Resolution.lean#L82-L103)
- [`Simple.depth_lower`](../Geometry/Resolution.lean#L145-L152)
- [`Simple.panel`](../Geometry/Resolution.lean#L121-L131)
- [`Simple.counts`](../Geometry/Resolution.lean#L133-L143)
- [`Simple.hard`](../Geometry/Main.lean#L50-L56)
- [`Simple.simple_family`](../Geometry/Main.lean#L84-L104)

## Robust

Adaptive and fixed tests with ambiguity

- [`Robust.adaptive`](../Geometry/Robust.lean#L134-L135)
- [`Robust.live_adaptive`](../Geometry/Robust.lean#L166-L175)
- [`Robust.fixed`](../Geometry/Robust.lean#L160-L164)
- [`Robust.ambiguity_iff`](../Geometry/Robust.lean#L148-L158)

## Incomplete

Incomplete observations

- [`Incomplete.build`](../Geometry/FlagCore.lean#L244-L255)
- [`Incomplete.pairStep`](../Geometry/FlagCore.lean#L132-L210)
- [`Incomplete.Pair.omit`](../Geometry/FlagCore.lean#L265-L272)
- [`Incomplete.uniformPad`](../Geometry/Realize.lean#L71-L119)
- [`Incomplete.realizes.hit`](../Geometry/Realize.lean#L166-L179)
- [`Incomplete.realizes.word`](../Geometry/Realize.lean#L181-L199)
- [`Incomplete.valid.strict`](../Geometry/Realize.lean#L203-L217)
- [`Incomplete.pairedCoverage`](../Geometry/Realize.lean#L222-L246)

## Marked

Recoloring and marked trajectories

- [`Marked.repeatState`](../Geometry/Marked.lean#L52-L77)
- [`Marked.Moves.keep`](../Geometry/Marked.lean#L94-L103)
- [`Marked.Moves.back`](../Geometry/Marked.lean#L105-L115)
- [`Marked.arcs_move`](../Geometry/Marked.lean#L139-L150)
- [`Marked.equalCoefficients`](../Geometry/Marked.lean#L159-L170)
- [`Marked.minimumEffort`](../Geometry/Trajectories.lean#L48-L58)
- [`Marked.equalSums`](../Geometry/Trajectories.lean#L64-L79)
- [`Marked.closedHistories`](../Geometry/Trajectories.lean#L90-L111)

## SumDial

Representations, growth and delayed changes

- [`SumDial.Forces.spacing`](../Geometry/SumGap.lean#L55-L122)
- [`SumDial.Scheme.spaced`](../Geometry/SumCount.lean#L44-L53)
- [`SumDial.Scheme.reflect`](../Geometry/SumCount.lean#L97-L138)
- [`SumDial.Scheme.step`](../Geometry/SumCount.lean#L164-L170)
- [`SumDial.Scheme.bound`](../Geometry/SumCount.lean#L180-L184)
- [`SumDial.achieve`](../Geometry/SumShell.lean#L71-L92)
- [`SumDial.capacity`](../Geometry/SumShell.lean#L94-L100)
- [`SumDial.geometric`](../Geometry/SumShell.lean#L102-L108)
- [`SumDial.Scheme.firstForced`](../Geometry/SumUnique.lean#L87-L115)
- [`SumDial.Scheme.rigidity`](../Geometry/SumStability.lean#L47-L49)
- [`SumDial.Scheme.excess`](../Geometry/SumStability.lean#L19-L37)
- [`SumDial.Scheme.stable`](../Geometry/SumStability.lean#L39-L45)
- [`SumDial.canChange`](../Geometry/SumStability.lean#L80-L119)
- [`SumDial.Forces.pairGap`](../Geometry/Changing.lean#L107-L113)
- [`SumDial.Forces.tripleStrong`](../Geometry/Changing.lean#L115-L138)
- [`SumDial.Forces.tripleGap`](../Geometry/Changing.lean#L140-L145)
- [`SumDial.Walk.bound`](../Geometry/Walk.lean#L27-L44)
- [`SumDial.turn_fib`](../Geometry/Walk.lean#L51-L61)
- [`SumDial.Walk.stability`](../Geometry/Walk.lean#L81-L97)
- [`SumDial.Alternating.exchange`](../Geometry/Alternating.lean#L33-L40)
- [`SumDial.Alternating.anti`](../Geometry/Alternating.lean#L50-L58)
- [`SumDial.Alternating.build`](../Geometry/Alternating.lean#L156-L162)
- [`SumDial.Alternating.exactSize`](../Geometry/Alternating.lean#L164-L172)
- [`SumDial.Forces.reflectBack`](../Geometry/Reflections.lean#L34-L43)
- [`SumDial.gap_fib`](../Geometry/Reflections.lean#L74-L79)
- [`SumDial.Walk.between`](../Geometry/Second.lean#L5-L27)
- [`SumDial.Walk.second`](../Geometry/Second.lean#L119-L142)
- [`SumDial.Walk.stray`](../Geometry/Next.lean#L21-L43)
- [`SumDial.Walk.alt`](../Geometry/Next.lean#L50-L57)
- [`SumDial.Walk.allowedNext`](../Geometry/Next.lean#L79-L95)
- [`SumDial.extend`](../Geometry/Extension.lean#L60-L81)
- [`SumDial.spectrum`](../Geometry/Extension.lean#L83-L89)
- [`SumDial.secondSharp`](../Geometry/Extension.lean#L115-L117)
- [`SumDial.firstTwo`](../Geometry/Extension.lean#L119-L126)
- [`SumDial.Forces.mixed`](../Geometry/Runs.lean#L6-L16)
- [`SumDial.Walk.close`](../Geometry/Runs.lean#L35-L87)
- [`SumDial.Walk.insert`](../Geometry/Insert.lean#L12-L74)
- [`SumDial.Walk.upperEdge`](../Geometry/Insert.lean#L76-L89)
- [`SumDial.Walk.drop`](../Geometry/Rise.lean#L42-L69)
- [`SumDial.Walk.project`](../Geometry/Rise.lean#L71-L95)
- [`SumDial.startCost`](../Geometry/Launch.lean#L58-L81)
- [`SumDial.priceFib`](../Geometry/Accumulate.lean#L13-L23)
- [`SumDial.Paid.next`](../Geometry/Accumulate.lean#L55-L60)
- [`SumDial.Walk.delay`](../Geometry/Accumulate.lean#L82-L97)
- [`SumDial.Walk.grow`](../Geometry/Attach.lean#L53-L96)
- [`SumDial.lasting`](../Geometry/Stream.lean#L67-L96)
- [`SumDial.forever`](../Geometry/Schedule.lean#L47-L49)
- [`SumDial.sharpDelay`](../Geometry/Schedule.lean#L51-L59)
- [`SumDial.delayThreshold`](../Geometry/Schedule.lean#L61-L69)
- [`SumDial.singleCost`](../Geometry/FirstDelay.lean#L14-L31)
- [`SumDial.Walk.firstCost`](../Geometry/FirstDelay.lean#L44-L65)
- [`SumDial.firstSharp`](../Geometry/FirstDelay.lean#L69-L94)
- [`SumDial.firstThreshold`](../Geometry/FirstDelay.lean#L96-L104)
- [`SumDial.envelope`](../Geometry/Early.lean#L13-L49)
- [`SumDial.Walk.early`](../Geometry/Early.lean#L62-L73)
- [`SumDial.sharpEarly`](../Geometry/Early.lean#L75-L90)

## Dials

Contraction, clocks and settings

- [`Dials.contraction`](../Geometry/Sigmoid.lean#L33-L43)
- [`Dials.nearer`](../Geometry/Sigmoid.lean#L101-L112)
- [`Dials.centered`](../Geometry/Sigmoid.lean#L114-L123)
- [`Dials.tanh_square_lower`](../Geometry/Sigmoid.lean#L83-L92)
- [`Dials.clock_bounds`](../Geometry/Clock.lean#L55-L63)
- [`Dials.memory_bound`](../Geometry/Clock.lean#L82-L90)
- [`Dials.cost_formula`](../Geometry/Penalty.lean#L32-L38)
- [`Dials.cost_upper`](../Geometry/Penalty.lean#L60-L74)
- [`Dials.cost_lower`](../Geometry/Penalty.lean#L76-L96)
- [`Dials.products`](../Geometry/Streams.lean#L42-L70)
- [`Dials.reach`](../Geometry/Streams.lean#L130-L141)
- [`Dials.Edge.width`](../Geometry/Clamp.lean#L19-L21)
- [`Dials.Edge.forced`](../Geometry/Clamp.lean#L126-L152)
- [`Dials.Edge.decode`](../Geometry/Targets.lean#L60-L65)
- [`Dials.Edge.represent`](../Geometry/Targets.lean#L81-L89)
- [`Dials.Edge.safety`](../Geometry/Targets.lean#L100-L114)
- [`Dials.Edge.requires`](../Geometry/Edges.lean#L20-L48)
- [`Dials.Edge.sufficient`](../Geometry/Edges.lean#L64-L86)
- [`Dials.Edge.no_shortcut`](../Geometry/Graph.lean#L27-L33)
- [`Dials.Edge.chosen_size`](../Geometry/Graph.lean#L62-L76)
- [`Dials.Edge.setting_equivalence`](../Geometry/Graph.lean#L98-L119)

## Duplex

Encoding and decoding using recurrent histories

- [`Duplex.arc_bounds`](../Geometry/Inverse.lean#L129-L146)
- [`Duplex.inv_bound`](../Geometry/FloorArc.lean#L52-L76)
- [`Duplex.enclosure`](../Geometry/Radii.lean#L98-L129)
- [`Duplex.targets`](../Geometry/Tile.lean#L91-L101)
- [`Duplex.certified_sound`](../Geometry/Tile.lean#L80-L89)
- [`Duplex.return_word`](../Geometry/Rectangle.lean#L119-L127)
- [`Duplex.branch_ctl`](../Geometry/Traps.lean#L100-L108)
- [`Duplex.arbitrary`](../Geometry/Orbit.lean#L42-L52)
- [`Duplex.net`](../Geometry/Orbit.lean#L54-L62)
- [`Duplex.once`](../Geometry/Orbit.lean#L82-L88)
- [`Duplex.twice`](../Geometry/Orbit.lean#L90-L98)
- [`Duplex.paired_control`](../Geometry/Register.lean#L67-L74)
- [`Duplex.zero_fails`](../Geometry/TwoUnit.lean#L71-L87)
- [`Duplex.score_near`](../Geometry/TwoUnit.lean#L89-L103)
- [`Duplex.score_good`](../Geometry/TwoUnit.lean#L105-L116)
- [`Duplex.words`](../Geometry/TwoWords.lean#L63-L68)
- [`Duplex.unique_label`](../Geometry/TwoWords.lean#L42-L49)
- [`Duplex.need_one`](../Geometry/TwoWords.lean#L70-L82)
- [`Duplex.can_edit`](../Geometry/TwoWords.lean#L84-L94)
- [`Duplex.decoded_size`](../Geometry/Duplex.lean#L28-L41)
- [`Duplex.universal`](../Geometry/Duplex.lean#L74-L99)

## Mirror

Calibration and interleaving

- [`Mirror.Local.back`](../Geometry/Flight.lean#L79-L83)
- [`Mirror.Scaled.ok`](../Geometry/ScalePair.lean#L50-L65)
- [`Mirror.Bend.criterion`](../Geometry/Magnitude.lean#L12-L36)
- [`Mirror.Bend.net`](../Geometry/Return.lean#L79-L89)
- [`Mirror.anchor_exists`](../Geometry/Anchor.lean#L51-L94)
- [`Mirror.Anchor.slopes`](../Geometry/Shape.lean#L80-L89)
- [`Mirror.Anchor.it_sec`](../Geometry/Rises.lean#L57-L73)
- [`Mirror.Anchor.cubic`](../Geometry/TaylorBase.lean#L67-L86)
- [`Mirror.square_error`](../Geometry/Bending.lean#L29-L51)
- [`Mirror.Anchor.turn_order`](../Geometry/CurvePower.lean#L46-L51)
- [`Mirror.all_turns`](../Geometry/Rotation.lean#L72-L81)
- [`Mirror.settings`](../Geometry/Band.lean#L56-L68)
- [`Mirror.tune`](../Geometry/Tune.lean#L52-L71)
- [`Mirror.Square.pair`](../Geometry/Lane.lean#L56-L74)
- [`Mirror.Tune.word`](../Geometry/LaneNet.lean#L21-L39)
- [`Mirror.play_round`](../Geometry/Wheel.lean#L56-L60)
- [`Mirror.play_next`](../Geometry/Wheel.lean#L62-L70)
- [`Mirror.Tune.interleave`](../Geometry/Turns.lean#L63-L74)
- [`Mirror.Tune.output`](../Geometry/Signal.lean#L66-L68)
- [`Mirror.independent`](../Geometry/Independent.lean#L21-L28)
- [`Mirror.Tune.budget`](../Geometry/ResolutionRing.lean#L33-L58)
- [`Mirror.omitted_error`](../Geometry/LeaveOut.lean#L55-L63)
- [`Mirror.Tune.fits`](../Geometry/Aims.lean#L47-L78)
- [`Mirror.Tune.no_write`](../Geometry/Dial.lean#L43-L57)
- [`Mirror.Tune.force`](../Geometry/Dial.lean#L76-L85)
- [`Mirror.Tune.setting`](../Geometry/Calibration.lean#L55-L69)
- [`Mirror.closest_member`](../Geometry/Labeling.lean#L42-L66)
- [`Mirror.Tune.sheet`](../Geometry/Selector.lean#L59-L68)
- [`Mirror.Tune.around`](../Geometry/RealLevels.lean#L42-L50)
- [`Mirror.Sheet.budgets`](../Geometry/IntervalMenu.lean#L55-L58)
- [`Mirror.universal`](../Geometry/RingWidth.lean#L13-L39)
- [`Mirror.Rate.bottom`](../Geometry/Plot.lean#L85-L96)
- [`Mirror.Rate.upper3`](../Geometry/Plot.lean#L121-L130)
- [`Mirror.Bend.pre`](../Geometry/Window.lean#L35-L60)
- [`Mirror.Bend.error`](../Geometry/Window.lean#L62-L75)
- [`Mirror.Anchor.ok`](../Geometry/Rotation.lean#L64-L70)
- [`Mirror.Tune.integer`](../Geometry/Tune.lean#L37-L50)
- [`Mirror.Tune.decreasing`](../Geometry/RealLevels.lean#L18-L31)

## Coedit

Two edits and paired menus

- [`Coedit.projection`](../Geometry/Coedit.lean#L30-L49)
- [`Coedit.diagonal`](../Geometry/Coedit.lean#L51-L59)
- [`Coedit.duplicate`](../Geometry/Coedit.lean#L61-L62)
- [`Coedit.menu`](../Geometry/Coedit.lean#L64-L70)
- [`Coedit.translate`](../Geometry/Coedit.lean#L72-L76)
- [`Coedit.aim`](../Geometry/Coedit.lean#L78-L90)
- [`Coedit.unscaled`](../Geometry/Coedit.lean#L92-L106)
- [`Coedit.defect`](../Geometry/CoeditLoss.lean#L9-L15)
- [`Coedit.loss`](../Geometry/CoeditLoss.lean#L17-L44)
- [`Coedit.loss_negative`](../Geometry/CoeditLoss.lean#L46-L52)
- [`Coedit.gbounds`](../Geometry/Secant.lean#L12-L25)
- [`Coedit.secant`](../Geometry/Secant.lean#L50-L57)
- [`Coedit.tanh_two`](../Geometry/Secant.lean#L65-L77)
- [`Coedit.robustGap`](../Geometry/SecureWindow.lean#L44-L55)
- [`Coedit.twoNatural`](../Geometry/SecureWindow.lean#L90-L98)
- [`Coedit.noAux`](../Geometry/SecureWindow.lean#L76-L88)
- [`Coedit.windowStable`](../Geometry/SecureWindow.lean#L100-L129)
- [`Coedit.fill`](../Geometry/SecureWindow.lean#L131-L143)
- [`Coedit.words`](../Geometry/SlotWord.lean#L138-L143)
- [`Coedit.decode_success`](../Geometry/ReadLevel.lean#L48-L74)
- [`Coedit.Fits.read`](../Geometry/ReadLevel.lean#L98-L109)
- [`Coedit.Fits.supply`](../Geometry/ReadLevel.lean#L111-L130)
- [`Coedit.sound`](../Geometry/ThreeUnits.lean#L89-L125)
- [`Coedit.complete`](../Geometry/ThreeUnits.lean#L142-L156)
- [`Coedit.threeUnits`](../Geometry/ThreeUnits.lean#L158-L170)
- [`Coedit.dyadic`](../Geometry/ExactMenu.lean#L57-L62)
- [`Coedit.card_bound`](../Geometry/ExactMenu.lean#L67-L75)
- [`Coedit.universal`](../Geometry/ExactMenu.lean#L121-L133)
- [`Coedit.trajectory`](../Geometry/Literal.lean#L52-L55)
- [`Coedit.literal`](../Geometry/Literal.lean#L57-L66)
- [`Coedit.factor`](../Geometry/Factor.lean#L54-L95)
- [`Coedit.twoRoles`](../Geometry/TwoRoles.lean#L89-L101)
- [`Coedit.Experiment.score`](../Geometry/TwoRoles.lean#L121-L128)
- [`Coedit.Band.knobTest`](../Geometry/RoleMenu.lean#L51-L86)
- [`Coedit.Experiment.knobs`](../Geometry/RoleMenu.lean#L118-L128)
- [`Coedit.Experiment.union_bound`](../Geometry/RoleMenu.lean#L135-L143)
- [`Coedit.Experiment.exact`](../Geometry/RoleMenu.lean#L145-L152)
- [`Coedit.Experiment.arc`](../Geometry/RoleMenu.lean#L154-L157)
- [`Coedit.literalHit`](../Geometry/NetworkResult.lean#L15-L30)
- [`Coedit.canOnlySpendTwo`](../Geometry/NetworkResult.lean#L32-L42)
- [`Coedit.realization`](../Geometry/NetworkResult.lean#L44-L61)
